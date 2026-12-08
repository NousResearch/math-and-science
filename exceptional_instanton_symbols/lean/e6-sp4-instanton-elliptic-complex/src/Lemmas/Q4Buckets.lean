import Lemmas.Q4CertSources
import Mathlib.Tactic.Eval

namespace E6Sp4InstantonComplex.Q4Replay
set_option maxRecDepth 8192
set_option Elab.async false

-- All input weights are even. Work in half-residues modulo 32.
private def halfV : Array Nat := eval% (q4Vars.map fun v => (v % 64).toNat / 2).toArray
private def halfG : Array Nat := eval% (q4Gens.map fun v => (v % 64).toNat / 2).toArray
private def vr (i : Fin 42) : Nat := halfV.getD i.val 0
private def gr (g : Fin 36) : Nat := halfG.getD g.val 0
private theorem hvr : ∀ i : Fin 42, q4Pack (q4Var i) % 64 = 2 * (vr i : ℤ) := by decide +kernel
private theorem hgr : ∀ g : Fin 36, q4Pack (q4Gen g) % 64 = 2 * (gr g : ℤ) := by decide +kernel

private def enumeratePairs (r : Nat) : List (Fin 42 × Fin 42) :=
  (List.finRange 42).flatMap fun i =>
    ((List.finRange 42).filter (fun j => decide (i < j ∧ (vr i + vr j) % 32 = r))).map fun j => (i,j)

-- Store increasing (i,j) pairs once, grouped by their combined half-residue.
-- eval% emits literal data, whose ordered contents are then checked by the kernel.
private def pairs : Array (List (Fin 42 × Fin 42)) := eval% ((List.range 32).map enumeratePairs).toArray
private def lookup (r : Fin 32) := pairs.getD r.val []
set_option maxHeartbeats 4000000 in
private theorem pairs_eq : ∀ r : Fin 32, lookup r = enumeratePairs r.val := by decide +kernel

private def pairIndex (b : Fin 64) (g : Fin 36) : Fin 32 :=
  ⟨(b.val / 2 + 32 - gr g) % 32, Nat.mod_lt _ (by decide)⟩

/-- For an even bucket, do one pair-list lookup per generator; odd buckets are empty.
The enumeration order is ascending generator, then first variable, then second variable. -/
def bucket (b : Fin 64) : List Q4Raw :=
  if b.val % 2 = 0 then
    (List.finRange 36).flatMap fun g =>
      (lookup (pairIndex b g)).map fun z => (z.1,z.2,g)
  else []

private theorem residue_iff (a c d : ℤ) (b : Fin 64) (ra rc rd : Nat)
    (ha : a % 64 = 2 * (ra:ℤ)) (hc : c % 64 = 2 * (rc:ℤ)) (hd : d % 64 = 2 * (rd:ℤ)) :
    (b.val % 2 = 0 ∧ (ra + rc) % 32 = (b.val / 2 + 32 - rd) % 32) ↔
    ((a + c + d) % 64).toNat = b.val := by omega

theorem bucket_spec (x : Q4Raw) (b : Fin 64) : x ∈ bucket b ↔
    x.1 < x.2.1 ∧ ((q4Pack (q4Var x.1 + q4Var x.2.1 + q4Gen x.2.2)) % 64).toNat = b.val := by
  rcases x with ⟨i,j,g⟩
  simp only [q4Pack_add]
  rw [← residue_iff _ _ _ b _ _ _ (hvr i) (hvr j) (hgr g)]
  by_cases hb : b.val % 2 = 0
  · simp [bucket, hb, pairs_eq, enumeratePairs, pairIndex]
  · simp [bucket, hb]

end E6Sp4InstantonComplex.Q4Replay
