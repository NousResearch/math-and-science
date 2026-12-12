"""Shared output paths and atomic writes for fresh replay artifacts."""

import json
import os
import tempfile
from pathlib import Path


DEFAULT_OUTPUT_DIR = Path("replay-results")
PART1_CERTIFICATE = "part1_certificate.json"


def write_json_atomically(out_path: Path, record: dict, *, indent=None) -> None:
    """Replace a replay result only after complete serialization."""
    out_path.parent.mkdir(parents=True, exist_ok=True)
    fd, temp_name = tempfile.mkstemp(dir=out_path.parent)
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as output:
            json.dump(record, output, indent=indent)
        os.replace(temp_name, out_path)
    finally:
        Path(temp_name).unlink(missing_ok=True)
