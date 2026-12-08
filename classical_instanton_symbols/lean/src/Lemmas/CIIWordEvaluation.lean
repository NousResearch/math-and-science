import Lemmas.BicolorSymplecticIdeal
import Lemmas.CIIQuadraticExactTransfer
import Lemmas.CIICollapseSpan
namespace CartanClassicalInstantonSymbols
open Bicolor
abbrev CiiBare (q : ℕ) := Fin q × Fin 2
def ciiRow (b : Bool) : Fin 2 := if b then 0 else 1
noncomputable def ciiDetWord {q k : ℕ} (c : Fin k → Bool) (x : Fin k → CiiBare q) : CiiEval q k := fun v => (Matrix.of fun i t => ciiColor (ciiRow (c t)) (x t) (v i)).det
noncomputable def ciiFreeEv (q k : ℕ) : Free k (CiiBare q) →ₗ[ℂ] CiiEval q k := Finsupp.linearCombination ℂ (fun w => ciiDetWord w.1 w.2)
@[simp] lemma cii_free_letter {q k} (c : Fin k → Bool) (x : Fin k → CiiBare q) : ciiFreeEv q k (letter c x) = ciiDetWord c x := by simp [ciiFreeEv,letter]
lemma cii_det_perm {q k} (c : Fin k → Bool) (x : Fin k → CiiBare q) (p : Equiv.Perm (Fin k)) : ciiDetWord (c ∘ p) (x ∘ p) = sgn p • ciiDetWord c x := by
  funext v; exact Matrix.det_permute' p (Matrix.of fun i t => ciiColor (ciiRow (c t)) (x t) (v i))
lemma cii_signs_le (q k : ℕ) : signs k (CiiBare q) ≤ (ciiFreeEv q k).ker := by
  apply Submodule.span_le.mpr; intro z hz; cases hz with | swap c x p hp => simp [LinearMap.mem_ker,cii_det_perm,hp.sign]
noncomputable def ciiWordEv (q k : ℕ) : ExteriorWords k (CiiBare q) →ₗ[ℂ] CiiEval q k := (signs k (CiiBare q)).liftQ (ciiFreeEv q k) (cii_signs_le q k)
@[simp] lemma cii_eval_word {q k} (c : Fin k → Bool) (x : Fin k → CiiBare q) : ciiWordEv q k (wedgeWord c x) = ciiDetWord c x := cii_free_letter _ _
theorem cii_eval_prefix {q k} (b : Bool) (u : CiiBare q) (c : Fin k → Bool) (x : Fin k → CiiBare q) : ciiDetWord (Fin.cons b c) (Fin.cons u x) = ciiWedgeE q k (ciiColor (ciiRow b) u) (ciiDetWord c x) := by
  funext v; unfold ciiDetWord; rw [Matrix.det_succ_column_zero]; rfl
lemma cii_next_top (q k : ℕ) : ciiNext (⊤ : Submodule ℝ (Alt (Fin q × Fin 4) k)) = ⊤ := by
  classical
  let e := (Fintype.equivFin (Fin q × Fin 4)).symm
  apply cii_collapse_span e
  intro a; let y := e ∘ a
  change ciiMinor y ∈ _
  have he : y = Fin.cons (y 0) (Fin.tail y) := (Fin.cons_self_tail y).symm
  rw [he, ← ciiMinor_wedge]; exact Submodule.subset_span ⟨_,_, trivial,rfl⟩
end CartanClassicalInstantonSymbols
