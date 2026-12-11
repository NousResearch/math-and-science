#!/usr/bin/env python3
"""Zero-dependency integrity checker for verification manifests, packaged Lean
sources, comparator receipt logs, and README receipt links across the repository."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent

TERMINAL_VERDICT_PATTERNS = (
    "Your solution is okay!",
    "kernel accepts the solution",
    "kernel rejected the solution",
)
LINK_RE = re.compile(r"\[[^\]]+\]\(([^)]*receipts/[^)#\s]+\.log)\)")


def sha256_file(path: Path, normalize_lf: bool = False) -> str:
    raw = path.read_bytes()
    if normalize_lf:
        raw = raw.replace(b"\r\n", b"\n")
    return hashlib.sha256(raw).hexdigest()


def check_exceptional_manifest() -> tuple[list[str], list[str]]:
    errors: list[str] = []
    warnings: list[str] = []
    base = ROOT / "exceptional_instanton_symbols"
    manifest_path = base / "verification.json"
    if not manifest_path.exists():
        errors.append(f"Missing manifest: {manifest_path.relative_to(ROOT)}")
        return errors, warnings

    data = json.loads(manifest_path.read_text(encoding="utf-8"))
    cases = data.get("cases", {})
    checked_files = 0
    plain_ok = 0
    paranoid_ok = 0

    print("=== [1] exceptional_instanton_symbols/verification.json ===")
    for cartan, info in cases.items():
        proj_dir = base / "lean" / info["project"]
        for rel_file, expected_sha in info.get("packaged_files_sha256", {}).items():
            fpath = proj_dir / rel_file
            if not fpath.exists():
                errors.append(f"[{cartan}] Missing packaged file: {fpath.relative_to(ROOT)}")
                continue
            actual_sha = sha256_file(fpath)
            checked_files += 1
            if actual_sha != expected_sha:
                errors.append(
                    f"[{cartan}] SHA-256 mismatch on {rel_file}: "
                    f"expected {expected_sha[:12]}..., got {actual_sha[:12]}..."
                )

        chall_path = proj_dir / "Challenge.lean"
        if chall_path.exists() and sha256_file(chall_path) != info.get("challenge_sha256"):
            errors.append(f"[{cartan}] challenge_sha256 mismatch")
        sol_path = proj_dir / "src" / "Main.lean"
        if sol_path.exists() and sha256_file(sol_path) != info.get("solution_sha256"):
            errors.append(f"[{cartan}] solution_sha256 mismatch")

        runs = info.get("comparator_runs", [])
        has_plain = any(r.get("mode") == "plain" and r.get("accepted") is True for r in runs)
        has_paranoid = any(r.get("mode") == "paranoid" and r.get("accepted") is True for r in runs)
        plain_ok += int(has_plain)
        paranoid_ok += int(has_paranoid)

        for run in runs:
            log_rel = run.get("log_file")
            if not log_rel:
                continue
            lpath = base / log_rel
            if not lpath.exists():
                errors.append(f"[{cartan}] Missing archived receipt log: {lpath.relative_to(ROOT)}")
                continue
            exp_lsha = run.get("log_sha256")
            if exp_lsha and sha256_file(lpath) != exp_lsha and sha256_file(lpath, normalize_lf=True) != exp_lsha:
                errors.append(f"[{cartan}] Receipt SHA-256 mismatch on {log_rel}")

        print(
            f"  {cartan:<6} | files={len(info.get('packaged_files_sha256', {})):3d} | "
            f"plain_accepted={str(has_plain):<5} | paranoid_accepted={str(has_paranoid):<5}"
        )

    print(
        f"  Verified {checked_files} packaged source hashes across {len(cases)} workspaces "
        f"(plain accepted: {plain_ok}/{len(cases)}, 6-kernel paranoid accepted: {paranoid_ok}/{len(cases)})."
    )
    return errors, warnings


def check_receipt_logs() -> list[str]:
    warnings: list[str] = []
    logs = sorted(p for p in ROOT.rglob("*.log") if "receipts" in p.parts)
    print(f"\n=== [2] Archived Comparator Receipt Logs ({len(logs)} files) ===")
    for lpath in logs:
        rel = lpath.relative_to(ROOT).as_posix()
        text = lpath.read_text(encoding="utf-8", errors="replace")
        lines = [ln.strip() for ln in text.splitlines() if ln.strip()]
        last_line = lines[-1] if lines else ""
        if not any(pat in last_line for pat in TERMINAL_VERDICT_PATTERNS):
            msg = f"Truncated or non-terminal receipt log: {rel} (EOF: {last_line[:72]!r})"
            warnings.append(msg)
            print(f"  [WARN] {msg}")
        for idx, raw_ln in enumerate(text.splitlines(), 1):
            if ("declaration uses 'sorry'" in raw_ln or "declaration uses `sorry`" in raw_ln) and "Challenge.lean" not in raw_ln:
                msg = f"Archived solution build log contains sorry warning: {rel}:L{idx} ({raw_ln.strip()})"
                warnings.append(msg)
                print(f"  [WARN] {msg}")
    if not warnings:
        print("  All archived receipt logs end cleanly with no sorry warnings.")
    return warnings


def check_readme_receipt_links() -> list[str]:
    warnings: list[str] = []
    print("\n=== [3] README Receipt Hyperlink Check ===")
    checked_links = 0
    missing_targets: set[str] = set()
    for readme in sorted(ROOT.rglob("README.md")):
        if ".lake" in readme.parts:
            continue
        text = readme.read_text(encoding="utf-8", errors="replace")
        for match in LINK_RE.finditer(text):
            rel_target = match.group(1)
            checked_links += 1
            target_path = (readme.parent / rel_target).resolve()
            if not target_path.exists():
                rel_missing = (readme.parent / rel_target).relative_to(ROOT).as_posix()
                if rel_missing not in missing_targets:
                    missing_targets.add(rel_missing)
                    msg = f"Missing receipt file referenced in {readme.relative_to(ROOT).as_posix()}: {rel_missing}"
                    warnings.append(msg)
                    print(f"  [WARN] {msg}")
    print(f"  Checked {checked_links} receipt links ({len(missing_targets)} missing targets on disk).")
    return warnings


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--strict",
        action="store_true",
        help="Return non-zero exit status on warnings (truncated or unarchived receipt logs) as well as hash errors.",
    )
    args = parser.parse_args()

    errors, manifest_warnings = check_exceptional_manifest()
    log_warnings = check_receipt_logs()
    link_warnings = check_readme_receipt_links()
    all_warnings = manifest_warnings + log_warnings + link_warnings

    print("\n=== Summary ===")
    print(f"  Hash / manifest errors : {len(errors)}")
    print(f"  Receipt audit warnings : {len(all_warnings)}")
    for err in errors:
        print(f"  [ERROR] {err}", file=sys.stderr)

    if errors or (args.strict and all_warnings):
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
