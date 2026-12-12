"""Exercise the replay entry points and storage in temporary directories."""

import io
import json
import os
import subprocess
import sys
import unittest
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch


SOURCE_DIR = Path(__file__).resolve().parents[1] / "src"
sys.path.insert(0, str(SOURCE_DIR))

import part1_exact_q_proof as part1
import part2_run_full_cover as part2
from replay_output import PART1_CERTIFICATE, write_json_atomically


class ReplayWorkflowTest(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.output_dir = self.root / "generated results"

    def test_part1_cli_propagates_verdict_and_output_dir(self):
        for verdict in (True, False):
            with self.subTest(verdict=verdict), ExitStack() as stack:
                stack.enter_context(patch.object(sys, "argv", ["part1", "--output-dir", str(self.output_dir)]))
                verify = stack.enter_context(patch.object(part1, "run_part1_exact_proof", return_value=(verdict, {})))
                self.assertEqual(part1.main(), 0 if verdict else 1)
                verify.assert_called_once_with(output_dir=self.output_dir)

    def test_all_verification_clis_reject_optimization(self):
        for script in ("part1_exact_q_proof.py", "part2_run_full_cover.py", "certify_point_witnesses.py"):
            for mode in ("flag", "environment"):
                with self.subTest(script=script, mode=mode):
                    env = {**os.environ, "PYTHONDONTWRITEBYTECODE": "1"}
                    env.pop("PYTHONOPTIMIZE", None)
                    args = [sys.executable]
                    if mode == "flag":
                        args.append("-O")
                    else:
                        env["PYTHONOPTIMIZE"] = "1"
                    args.append(str(SOURCE_DIR / script))
                    run = subprocess.run(
                        args, env=env, cwd=self.root, capture_output=True, text=True, timeout=30,
                    )
                    self.assertEqual(run.returncode, 1, run.stderr)
                    self.assertIn("Run without -O or PYTHONOPTIMIZE.", run.stderr)
                    self.assertNotIn("VERIFIED", run.stdout)
        self.assertEqual(list(self.root.iterdir()), [])

    def test_atomic_write_preserves_previous_result_on_serialization_failure(self):
        result = self.output_dir / "result.json"
        write_json_atomically(result, {"verified": True})
        with self.assertRaises(TypeError):
            write_json_atomically(result, {"not_json": object()})
        self.assertEqual(json.loads(result.read_text(encoding="utf-8")), {"verified": True})
        self.assertEqual(list(self.output_dir.iterdir()), [result])

    def test_part2_requires_part1_before_starting_workers(self):
        with patch.object(part2, "ProcessPoolExecutor") as pool, redirect_stderr(io.StringIO()) as stderr:
            self.assertFalse(part2.run_full_part2(output_dir=self.output_dir))
        pool.assert_not_called()
        self.assertIn("Part 1 result missing", stderr.getvalue())
        self.assertFalse(self.output_dir.exists())

    def test_part2_reports_checkpoint_provenance_and_preserves_result_on_failure(self):
        generated_part1 = self.output_dir / PART1_CERTIFICATE
        write_json_atomically(generated_part1, {"fixture": "generated"})
        explicit_part1 = self.root / "alternate-part1.json"
        write_json_atomically(explicit_part1, {"fixture": "explicit"})
        result_path = self.output_dir / "part2_certificate.json"
        checkpoint_path = self.output_dir / "part2_strips" / "strip_00.json"

        def certify_strip(task):
            index, q0, q1 = task
            return {
                "strip": index, "ok": True, "q": [q0, q1],
                "r_bot": "1/40", "r_top": "1/4", "count": 1,
                "boxes": [{"verified": True, "is_real": True, "sigma_mode": "half_q", "re_lambda_lb": "1/10"}],
            }

        # The fixtures exercise orchestration and leave the exact mathematical audits to the full replay.
        with ExitStack() as stack:
            stack.enter_context(redirect_stdout(io.StringIO()))
            stack.enter_context(patch.object(part2, "ProcessPoolExecutor", ThreadPoolExecutor))
            worker = stack.enter_context(patch.object(part2, "cover_strip", side_effect=certify_strip))
            audit = stack.enter_context(patch.object(part2, "audit_tiling_and_gluing", return_value={"fixture": True}))

            def run_cover(computed, cached, *, fresh=False, part1_input=None):
                worker.reset_mock()
                audit.reset_mock()
                self.assertTrue(part2.run_full_part2(
                    n_strips=2, workers=1, fresh=fresh, output_dir=self.output_dir,
                    part1_certificate=part1_input,
                ))
                self.assertEqual(worker.call_count, computed)
                audit.assert_called_once()
                self.assertEqual(audit.call_args.args[1], part1_input or generated_part1)
                result = json.loads(result_path.read_text(encoding="utf-8"))
                self.assertEqual(result["local_verification"]["verified_in_this_run"], computed)
                self.assertEqual(result["local_verification"]["read_from_checkpoints"], cached)
                self.assertIs(result["verified"], cached == 0)

            run_cover(2, 0)
            run_cover(0, 2, part1_input=explicit_part1)
            run_cover(2, 0, fresh=True)

            checkpoint = json.loads(checkpoint_path.read_text(encoding="utf-8"))
            write_json_atomically(checkpoint_path, {**checkpoint, "source_sha256": {}})
            run_cover(1, 1)

            checkpoint_path.write_text("{", encoding="utf-8")
            run_cover(1, 1)

            old_result = result_path.read_bytes()
            worker.side_effect = lambda task: {"strip": task[0], "ok": False, "error": "test failure"}
            audit.reset_mock()
            self.assertFalse(part2.run_full_part2(n_strips=2, workers=1, fresh=True, output_dir=self.output_dir))
            audit.assert_not_called()
            self.assertEqual(result_path.read_bytes(), old_result)


if __name__ == "__main__":
    unittest.main()
