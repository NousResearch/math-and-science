"""Run with python -m unittest test_refit_archive from this directory."""
import contextlib
import importlib.util
import io
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from refit_archive import file_hash

HERE = Path(__file__).resolve().parent
SCRIPT = HERE / "29_unified_verified_pipeline.py"
spec = importlib.util.spec_from_file_location("campbell_pipeline", SCRIPT)
pipeline = importlib.util.module_from_spec(spec)
spec.loader.exec_module(pipeline)
DATA = HERE / "data"


def snapshot(path):
    return {p.relative_to(path): file_hash(p) for p in path.rglob("*") if p.is_file()}


class ArchivedWorkers:
    """Replay known-good worker products while exercising the real orchestration and validation."""

    def __init__(self, max_workers):
        self.workers = max_workers

    def __enter__(self):
        return self

    def __exit__(self, *exc):
        return False

    def map(self, function, jobs):
        if function.func is pipeline.run_one_target:
            src = function.keywords["input_dir"]
            dest = function.keywords["output_dir"]
            records = pipeline.read_json(src / pipeline.SUMMARY)
            for _, row, *_ in jobs:
                key = str(row[0])
                for directory, suffix in (("masks", ".json"), ("posterior_draws", ".npz")):
                    rel = Path(directory) / (key + suffix)
                    (dest / directory).mkdir(exist_ok=True)
                    shutil.copyfile(src / rel, dest / rel)
                yield key, records[key]
        else:
            src = function.keywords["input_dir"]
            masks = function.keywords["masks_dir"]
            records = pipeline.read_json(src / pipeline.BENCHMARK)
            for sid, campbell in jobs:
                key = str(sid)
                if pipeline.read_json(masks / (key + ".json"))["source_id"] != campbell["source_id"]:
                    raise ValueError("TI benchmark read an unrelated mask")
                yield key, records[key]


class RefitArchiveTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.out = self.root / "out"

    def cli(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *map(str, args)], cwd=self.root,
                              capture_output=True, text=True)

    def replay(self, *args):
        with patch.object(pipeline, "ProcessPoolExecutor", ArchivedWorkers), \
                patch.object(sys, "argv", [str(SCRIPT), "--output-dir", str(self.out), *map(str, args)]), \
                contextlib.redirect_stdout(io.StringIO()):
            pipeline.main()
        return list(self.out.glob("run-*/complete"))

    def test_help_and_invalid_arguments_do_not_start_fits(self):
        self.assertEqual(self.cli("--help").returncode, 0)
        self.assertNotEqual(self.cli("--unknown-flag").returncode, 0)
        self.assertNotEqual(self.cli("--workers", 0).returncode, 0)
        self.assertFalse((self.root / "refit-runs").exists())

    def test_output_below_input_refused_through_symlink(self):
        alias = self.root / "alias"
        alias.symlink_to(DATA, target_is_directory=True)
        result = self.cli("--ti-only", "--input-dir", DATA, "--output-dir", alias / "invalid-output")
        self.assertIn("outside the input", result.stderr)
        self.assertFalse((alias / "invalid-output").exists())

    def test_real_worker_error_leaves_input_and_release_unchanged(self):
        target = str(pipeline.ROSTER[0][0])
        source = self.root / "input"
        raw = source / "raw_epochs"
        raw.mkdir(parents=True)
        for p in DATA.iterdir():
            if p.is_file():
                (source / p.name).symlink_to(p)
        (raw / f"epoch_astro_gs_{target}.parquet").write_bytes(b"broken parquet")
        before, original = snapshot(source), snapshot(DATA)
        result = self.cli("--target", target, "--workers", 1, "--input-dir", source, "--output-dir", self.out)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("Parquet", result.stderr)
        self.assertFalse(list(self.out.glob("*/complete")))
        partial, = self.out.glob("*/partial")
        self.assertEqual(pipeline.read_json(partial / "run.json")["status"], "partial")
        self.assertEqual(snapshot(source), before)
        self.assertEqual(snapshot(DATA), original)

    def test_full_output_then_independent_ti_only_run(self):
        full, = self.replay()
        receipt = pipeline.read_json(full / "run.json")
        self.assertEqual(receipt["status"], "complete")
        self.assertEqual(len(receipt["output_sha256"]), 26)
        self.assertEqual(len(receipt["campbell_seeds"]), 12)
        self.assertEqual(len(receipt["ti_seeds"]), 5)
        for rel, digest in receipt["output_sha256"].items():
            self.assertEqual(file_hash(full / rel), digest)
        ti, = set(self.replay("--ti-only", "--campbell-dir", full)) - {full}
        receipt = pipeline.read_json(ti / "run.json")
        self.assertEqual(receipt["campbell_input_dir"], str(full.resolve()))
        self.assertEqual(list(receipt["output_sha256"]), [pipeline.BENCHMARK])
        self.assertEqual(receipt["campbell_seeds"], {})
        self.assertFalse(list(self.out.glob("*/partial")))

    def test_ti_rejects_reordered_raw_epochs_and_changed_campbell_masks(self):
        import pyarrow as pa
        import pyarrow.parquet as pq

        full, = self.replay()
        sid = "3723361785181985280"
        source = self.root / "other-release"
        (source / "raw_epochs").mkdir(parents=True)
        for path in (DATA / "raw_epochs").iterdir():
            (source / "raw_epochs" / path.name).symlink_to(path)
        raw = source / "raw_epochs" / f"epoch_astro_gs_{sid}.parquet"
        original = raw.resolve()
        raw.unlink()
        rows = pq.read_table(original)
        pq.write_table(rows.take(pa.array(range(len(rows) - 1, -1, -1))), raw)
        with self.assertRaisesRegex(ValueError, "raw epoch digests differ"):
            self.replay("--ti-only", "--campbell-dir", full, "--input-dir", source)
        mask = full / "masks" / f"{sid}.json"
        mask.write_bytes(mask.read_bytes() + b" ")
        with self.assertRaisesRegex(ValueError, "output digest mismatch"):
            self.replay("--ti-only", "--campbell-dir", full)
        self.assertEqual(list(self.out.glob("*/complete")), [full])

    def test_post_worker_validation_keeps_bad_output_partial(self):
        before = snapshot(DATA)
        original = ArchivedWorkers.map
        def corrupt(pool, function, jobs):
            for sid, record in original(pool, function, jobs):
                record["m2_q"][1] += 1
                yield sid, record
        sid = str(pipeline.ROSTER[1][0])
        with patch.object(ArchivedWorkers, "map", corrupt), self.assertRaisesRegex(ValueError, "Summary disagrees"):
            self.replay("--target", sid)
        partial, = self.out.glob("*/partial")
        self.assertTrue((partial / "posterior_draws" / (sid + ".npz")).is_file())
        self.assertEqual(pipeline.read_json(partial / "run.json")["status"], "partial")
        self.assertFalse(list(self.out.glob("*/complete")))
        self.assertEqual(snapshot(DATA), before)


if __name__ == "__main__":
    unittest.main()
