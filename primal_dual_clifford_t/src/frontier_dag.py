"""Layer 1 Claim-and-Refutation SQLite DAG for Primal-Dual T-Count Frontier Tracking."""
from __future__ import annotations

import json
from pathlib import Path
import sqlite3
import time
from typing import Any, Dict, List, Optional


SCHEMA_SQL = """
CREATE TABLE IF NOT EXISTS challenges (
    id TEXT PRIMARY KEY,
    circuit TEXT NOT NULL,
    model TEXT NOT NULL,
    qc_sha256 TEXT NOT NULL,
    n_logical INTEGER NOT NULL,
    h_internal INTEGER NOT NULL,
    m_vars INTEGER NOT NULL,
    rho_nondeg INTEGER NOT NULL,
    t_raw INTEGER NOT NULL,
    t_merged INTEGER NOT NULL,
    sota_upper INTEGER NOT NULL,
    sota_source TEXT NOT NULL,
    l_proved INTEGER NOT NULL DEFAULT 0,
    u_best INTEGER NOT NULL,
    u_best_artifact TEXT,
    l_proved_artifact TEXT,
    created_at REAL NOT NULL,
    updated_at REAL NOT NULL
);

CREATE TABLE IF NOT EXISTS primal_claims (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    challenge_id TEXT NOT NULL REFERENCES challenges(id),
    claimed_t INTEGER NOT NULL,
    strategy TEXT NOT NULL,
    status TEXT NOT NULL, -- 'CERTIFIED', 'REFUTED', 'INCONCLUSIVE'
    layer2_ok INTEGER NOT NULL,
    layer3_ok INTEGER NOT NULL,
    lean_verified INTEGER NOT NULL DEFAULT 0,
    qasm_path TEXT,
    parity_npy_path TEXT,
    lean_project_id TEXT,
    n_cnot INTEGER,
    n_clifford_fixup INTEGER,
    diagnostics TEXT,
    created_at REAL NOT NULL
);

CREATE TABLE IF NOT EXISTS dual_claims (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    challenge_id TEXT NOT NULL REFERENCES challenges(id),
    bound_l INTEGER NOT NULL,
    method TEXT NOT NULL,
    status TEXT NOT NULL, -- 'CERTIFIED', 'REFUTED', 'OPEN'
    lean_project_id TEXT,
    theorem_name TEXT,
    comparator_mode TEXT,
    comparator_exit INTEGER,
    challenge_sha256 TEXT,
    solution_sha256 TEXT,
    diagnostics TEXT,
    created_at REAL NOT NULL
);

CREATE TABLE IF NOT EXISTS dead_ends (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    challenge_id TEXT NOT NULL REFERENCES challenges(id),
    polarity TEXT NOT NULL, -- 'primal' or 'dual'
    hypothesis TEXT NOT NULL,
    reason TEXT NOT NULL,
    created_at REAL NOT NULL
);
"""


class FrontierDAG:
    """SQLite-backed Primal-Dual Claim-and-Refutation frontier ledger."""

    def __init__(self, db_path: str | Path) -> None:
        self.db_path = Path(db_path)
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(str(self.db_path))
        self.conn.row_factory = sqlite3.Row
        self.conn.executescript(SCHEMA_SQL)
        self.conn.commit()

    def close(self) -> None:
        self.conn.close()

    def register_challenge(self, entry: Dict[str, Any]) -> str:
        cid = f"{entry['circuit']}__{entry['model']}"
        now = time.time()
        self.conn.execute(
            """
            INSERT INTO challenges (
                id, circuit, model, qc_sha256, n_logical, h_internal, m_vars, rho_nondeg,
                t_raw, t_merged, sota_upper, sota_source, l_proved, u_best, created_at, updated_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(id) DO UPDATE SET
                qc_sha256=excluded.qc_sha256,
                sota_upper=excluded.sota_upper,
                sota_source=excluded.sota_source,
                updated_at=excluded.updated_at
            """,
            (
                cid, entry["circuit"], entry["model"], entry["qc_sha256"],
                entry["n_logical"], entry["h_internal"], entry["m_vars"], entry["rho_nondeg"],
                entry["t_raw"], entry["t_merged"], entry["sota_upper"], entry["sota_source"],
                0, entry["t_merged"], now, now,
            ),
        )
        self.conn.commit()
        return cid

    def record_primal(
        self,
        challenge_id: str,
        claimed_t: int,
        strategy: str,
        layer2_ok: bool,
        layer3_ok: bool,
        qasm_path: Optional[str] = None,
        parity_npy_path: Optional[str] = None,
        lean_project_id: Optional[str] = None,
        lean_verified: bool = False,
        n_cnot: Optional[int] = None,
        n_clifford_fixup: Optional[int] = None,
        diagnostics: str = "",
    ) -> int:
        status = "CERTIFIED" if (layer2_ok and layer3_ok) else "REFUTED"
        now = time.time()
        cur = self.conn.execute(
            """
            INSERT INTO primal_claims (
                challenge_id, claimed_t, strategy, status, layer2_ok, layer3_ok, lean_verified,
                qasm_path, parity_npy_path, lean_project_id, n_cnot, n_clifford_fixup, diagnostics, created_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                challenge_id, claimed_t, strategy, status, int(layer2_ok), int(layer3_ok), int(lean_verified),
                qasm_path, parity_npy_path, lean_project_id, n_cnot, n_clifford_fixup, diagnostics, now,
            ),
        )
        if status == "CERTIFIED":
            row = self.conn.execute("SELECT u_best FROM challenges WHERE id=?", (challenge_id,)).fetchone()
            if row is not None and claimed_t < row["u_best"]:
                self.conn.execute(
                    "UPDATE challenges SET u_best=?, u_best_artifact=?, updated_at=? WHERE id=?",
                    (claimed_t, qasm_path, now, challenge_id),
                )
        self.conn.commit()
        return int(cur.lastrowid)

    def record_dual(
        self,
        challenge_id: str,
        bound_l: int,
        method: str,
        status: str,
        lean_project_id: Optional[str] = None,
        theorem_name: Optional[str] = None,
        comparator_mode: Optional[str] = None,
        comparator_exit: Optional[int] = None,
        challenge_sha256: Optional[str] = None,
        solution_sha256: Optional[str] = None,
        diagnostics: str = "",
    ) -> int:
        now = time.time()
        cur = self.conn.execute(
            """
            INSERT INTO dual_claims (
                challenge_id, bound_l, method, status, lean_project_id, theorem_name,
                comparator_mode, comparator_exit, challenge_sha256, solution_sha256, diagnostics, created_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                challenge_id, bound_l, method, status, lean_project_id, theorem_name,
                comparator_mode, comparator_exit, challenge_sha256, solution_sha256, diagnostics, now,
            ),
        )
        if status == "CERTIFIED" and comparator_exit == 0:
            row = self.conn.execute("SELECT l_proved FROM challenges WHERE id=?", (challenge_id,)).fetchone()
            if row is not None and bound_l > row["l_proved"]:
                self.conn.execute(
                    "UPDATE challenges SET l_proved=?, l_proved_artifact=?, updated_at=? WHERE id=?",
                    (bound_l, f"{lean_project_id}:{theorem_name}", now, challenge_id),
                )
        self.conn.commit()
        return int(cur.lastrowid)

    def record_dead_end(self, challenge_id: str, polarity: str, hypothesis: str, reason: str) -> None:
        self.conn.execute(
            "INSERT INTO dead_ends (challenge_id, polarity, hypothesis, reason, created_at) VALUES (?, ?, ?, ?, ?)",
            (challenge_id, polarity, hypothesis, reason, time.time()),
        )
        self.conn.commit()

    def frontier_summary(self) -> List[Dict[str, Any]]:
        rows = self.conn.execute("SELECT * FROM challenges ORDER BY m_vars, circuit").fetchall()
        return [dict(r) for r in rows]

    def format_markdown_table(self) -> str:
        rows = self.frontier_summary()
        lines = [
            "| Circuit | Model | m | rho | Raw T | SOTA (Dec 2026) | Frontier `[L_proved, U_best]` | Gap | Status |",
            "|---|---|---:|---:|---:|---:|---|---:|---|",
        ]
        for r in rows:
            gap = r["u_best"] - r["l_proved"]
            if gap == 0 and r["l_proved"] > 0:
                status = "CLOSED (EXACT OPT)"
            elif r["u_best"] < r["sota_upper"]:
                status = f"NEW SOTA (-{r['sota_upper'] - r['u_best']} vs pub!)"
            elif r["u_best"] == r["sota_upper"]:
                status = "MATCHES SOTA"
            else:
                status = f"+{r['u_best'] - r['sota_upper']} vs SOTA"
            lines.append(
                f"| `{r['circuit']}` | `{r['model']}` | {r['m_vars']} | {r['rho_nondeg']} | "
                f"{r['t_raw']} | {r['sota_upper']} | `[{r['l_proved']}, {r['u_best']}]` | {gap} | {status} |"
            )
        return "\n".join(lines)
