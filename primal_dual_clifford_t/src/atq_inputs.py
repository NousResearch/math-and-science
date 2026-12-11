"""Load a published AlphaTensor-Quantum finite-field decomposition."""
from pathlib import Path

import numpy as np


def load_atq_parity(path: Path, key: str, n_vars: int) -> np.ndarray:
    """Read the first solution as a variables-by-parities binary matrix."""
    with np.load(path, allow_pickle=False) as archive:
        solutions = archive[key]
    if solutions.dtype != np.bool_ or solutions.ndim != 3:
        raise ValueError(f"{key} must contain a 3-D Boolean array")
    n_solutions, n_parities, width = solutions.shape
    if n_solutions == 0 or n_parities == 0 or width != n_vars:
        raise ValueError(f"{key} has shape {solutions.shape}, expected nonempty solutions of width {n_vars}")
    return solutions[0].T.astype(np.uint8)
