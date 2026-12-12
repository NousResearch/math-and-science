"""Provenance and completion checks for Gaia raw-epoch refits."""
import hashlib
import importlib.metadata
import json
import platform
import subprocess
from pathlib import Path

import numpy as np


def file_hash(path):
    with path.open("rb") as source:
        digest = hashlib.sha256()
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            digest.update(chunk)
        return digest.hexdigest()


def provenance(script, inputs, campbell_seeds, ti_seeds, workers):
    revision = None
    changed = None
    try:
        def git(*args):
            return subprocess.run(["git", "--no-optional-locks", "-C", str(script.parent), *args], check=True,
                                  capture_output=True, text=True).stdout.strip()
        git("ls-files", "--error-unmatch", "--", script.name)
        revision = git("rev-parse", "HEAD")
        changed = bool(git("status", "--porcelain", "--", script.name, Path(__file__).name))
    except (FileNotFoundError, subprocess.CalledProcessError):
        pass  # A source distribution may have no Git metadata; retain exact file hashes.
    return {
        "status": "partial", "git_revision": revision, "workflow_files_modified": changed,
        "workflow_sha256": {p.name: file_hash(p) for p in (script, Path(__file__))},
        "input_sha256": {str(p): file_hash(p) for p in sorted(set(inputs))},
        "python": platform.python_version(), "workers": workers,
        "dependencies": {n: importlib.metadata.version(n) for n in ("astropy", "emcee", "numpy", "pyarrow", "scipy")},
        "campbell_seeds": campbell_seeds, "ti_seeds": ti_seeds,
    }


def validate_mask(mask, record, sid):
    if (str(mask["source_id"]), str(record["source_id"])) != (sid, sid):
        raise ValueError(f"Source ID mismatch for {sid}")
    for label, channel in (("al", "astro"), ("rv", "rv")):
        keep = mask[f"{label}_mask"]
        counts = (len(keep), sum(keep), len(keep) - sum(keep))
        saved = tuple(mask[f"n_{label}_{key}"] for key in ("total", "used", "clipped"))
        if any(type(x) is not bool for x in keep) or counts != saved or counts[1:] != (
            record[f"n_{channel}_used"], record[f"n_{channel}_clipped"]
        ):
            raise ValueError(f"Inconsistent {label} mask for {sid}")


def validate_draws(path, record):
    joint = record["mode"] == "JOINT_ASTRO_RV"
    if not joint and record["mode"] != "ASTRO_ONLY":
        raise ValueError(f"Unknown fit mode in {path.name}")
    dim = 10 if joint else 8
    scalar_draws = "P e om Om lam0 T0 a0 inc_deg plx plx_zp m1 m2 A2_zp jit_al K1_pred ensemble_id".split()
    if joint:
        scalar_draws += ["K1", "jit_rv", "eps_zp", "l_zp"]
    shapes = {key: (4000,) for key in scalar_draws}
    shapes.update(b5_draws=(4000, 5), ordered_chains=(2, 100, 32, dim),
                  ordered_lp=(2, 100, 32), map_th=(dim,), b5_map=(5,))
    if joint:
        shapes["gam_map"] = (1,)
    with np.load(path, allow_pickle=False) as draws:
        for key, shape in shapes.items():
            values = draws[key]
            if values.shape != shape or not np.isfinite(values).all():
                raise ValueError(f"Invalid {key} draws in {path.name}")
        if not np.array_equal(draws["ensemble_id"], np.repeat([0, 1], 2000)):
            raise ValueError(f"Inconsistent ensemble IDs in {path.name}")
        for key, field in (("P", "P_q"), ("e", "e_q"), ("m2", "m2_q"), ("plx_zp", "plx_zp_q")):
            if not np.allclose(np.percentile(draws[key], [16, 50, 84]), record[field], rtol=1e-11, atol=1e-13):
                raise ValueError(f"Summary disagrees with {key} draws in {path.name}")


def validate_ti(result, record):
    med = np.asarray(result["m2_flat_ti_5seeds"], dtype=float)
    delta = np.asarray(result["delta_ti_minus_campbell_5seeds"], dtype=float)
    if (med.shape != (5,) or delta.shape != (5,) or not np.isfinite(med).all()
            or not np.isfinite(delta).all() or result["prior_P_bounds"] != record["prior_P_bounds"]
            or result["m2_campbell_med"] != round(record["m2_q"][1], 4)
            or not np.allclose(med - record["m2_q"][1], delta, atol=1.01e-4, rtol=0)):
        raise ValueError("Invalid TI seed results or Campbell reference")
    reported = [result["delta_mean"], result["delta_sd"], *result["delta_range"]]
    expected = [delta.mean(), delta.std(ddof=1), delta.min(), delta.max()]
    if not np.allclose(reported, expected, atol=5.01e-5, rtol=0):
        raise ValueError("Invalid five-seed TI summary")


def check_campbell_inputs(campbell_dir, raw_epochs, input_digests, summary_name):
    previous = json.loads((campbell_dir / "run.json").read_text(encoding="utf-8"))
    if previous["status"] != "complete" or campbell_dir.name == "partial":
        raise ValueError("TI requires a completed Campbell run")
    old_source = Path(previous["input_dir"])
    for sid, path in raw_epochs.items():
        old_raw = old_source / "raw_epochs" / path.name
        if previous["input_sha256"].get(str(old_raw)) != input_digests[str(path)]:
            raise ValueError(f"Campbell and TI raw epoch digests differ for {sid}")
    for rel in [summary_name, *(f"masks/{sid}.json" for sid in raw_epochs)]:
        if previous["output_sha256"].get(rel) != input_digests[str(campbell_dir / rel)]:
            raise ValueError(f"Campbell output digest mismatch for {rel}")
