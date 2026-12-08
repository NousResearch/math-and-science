import Lemmas.Q4FineBridge
import Lemmas.Q4FineScatter
import Mathlib.Tactic.Eval
namespace E6Sp4InstantonComplex.Q4Fine
open ThreeRow
set_option maxRecDepth 8192
set_option Elab.async false
/-- Quotient of each even packed weight modulo 1024. -/
def color (w : Q4Weight) : Fin 512 := ⟨(q4Pack w % 1024).toNat / 2, by omega⟩
private def vv : Array ℕ := eval% (q4Vars.map fun z => ((z % 1024).toNat / 2)).toArray
private def gg : Array ℕ := eval% (q4Gens.map fun z => ((z % 1024).toNat / 2)).toArray
private def vi (i : U) := vv.getD i.val 0
private def gi (g : Fin 36) := gg.getD g.val 0
private theorem hvi : ∀ i : Fin 42, q4Pack (q4Var i) % 1024 = 2 * (vi i : ℤ) := by decide +kernel
private theorem hgi : ∀ g : Fin 36, q4Pack (q4Gen g) % 1024 = 2 * (gi g : ℤ) := by decide +kernel
private def pairs : List (U × U) := (List.finRange 42).flatMap fun i => ((List.finRange 42).filter (i < ·)).map (i,·)
private def key (p : U × U) : Fin 512 := ⟨(vi p.1 + vi p.2) % 512, by omega⟩
private def arr : Array (List (U × U)) := eval% scatter key pairs
set_option maxHeartbeats 4000000 in
private theorem arr_correct : arr = scatter key pairs := by decide +kernel
private def needed (b : Fin 512) (g : Fin 36) : Fin 512 := ⟨(b.val + 512 - gi g) % 512, by omega⟩
private def lookup (b : Fin 512) := (arr[b.val]?).getD []
/-- Thirty-six pair-table lookups, never a scan of all source triples. -/
def bucket (b : Fin 512) : List Q4Raw := (List.finRange 36).flatMap fun g => (lookup (needed b g)).map fun z => (z.1,z.2,g)
private theorem lookup_spec (b : Fin 512) (p : U × U) : p ∈ lookup b ↔ p.1 < p.2 ∧ key p = b := by
  rw [lookup,arr_correct,mem_scatter]
  obtain ⟨i,j⟩ := p; simp [pairs]
private theorem key_iff (i j : U) (g : Fin 36) (b : Fin 512) : key (i,j) = needed b g ↔ color (weight (i,j,g)) = b := by
  simp only [Fin.ext_iff, key, needed, color, weight, q4Pack_add]
  have hi := hvi i; have hj := hvi j; have hg := hgi g; have hb := b.isLt
  omega
theorem bucket_spec (b : Fin 512) (x : Q4Raw) : x ∈ bucket b ↔ x.1 < x.2.1 ∧ color (weight x) = b := by
  rcases x with ⟨i,j,g⟩
  simp [bucket,lookup_spec,←key_iff]
attribute [local irreducible] q4Weights q4Matrix Q4Replay.fastRow color weight bucket
/-- Any certified row-production and rank implementation can use this partition. -/
theorem total512 (d : Bool) (n : Fin 512 → ℕ) (h : ∀ b, Module.finrank ℂ (ThreeEC.space ((bucket b).map (Q4Replay.fastRow d))) = n b) : (∑ w ∈ q4Weights, (q4Matrix d w).rank) = ∑ b, n b := total_from_shards color d bucket n bucket_spec h
end E6Sp4InstantonComplex.Q4Fine
