import Lemmas.TrPullRank
import Lemmas.OrbitDetect
namespace E6Sp4InstantonComplex
noncomputable section
def orbitVec (l : List (Fin 42 × ℤ)) : CV := (l.map fun p => (p.2:ℂ) • trCB p.1).sum
private theorem orbitDual (l : List (Fin 42 × ℤ)) (z : CV) : trCB.constr ℂ z (orbitVec l) = orbitEval z l := by
  induction l with
  | nil => simp [orbitVec,orbitEval]
  | cons p l ih => simp only [orbitVec,orbitEval,List.map_cons,List.sum_cons, map_add,map_smul,Module.Basis.constr_basis,smul_eq_mul] at *; rw [ih]
theorem orbit_expose_of_actions (h : ∀ m : Fin 42, ∃ e : CV ≃ₗ[ℂ] CV, (2:ℂ) • e (trCB 0) = orbitVec (orbitColumn m) ∧ ∀ g, trPull e 2 (splitForm g) ∈ C2a) (z : CV) (hz : z ≠ 0) : ∃ y : CV, y 0 ≠ 0 ∧ RankTriple y = RankTriple z := by
  obtain ⟨m,hm⟩ := orbit_translate_detect z hz
  obtain ⟨e,he,hg⟩ := h m
  refine ⟨trPull1 e z, ?_, ?_⟩
  · intro hn
    change (trCB.constr ℂ z) (e (trCB 0)) = 0 at hn
    apply hm
    rw [←orbitDual,←he,map_smul,hn,smul_zero]
  · have hle : C2a.map (trPull e 2).toLinearMap ≤ C2a := by
      apply Submodule.map_le_iff_le_comap.mpr
      apply Submodule.span_le.mpr
      rintro _ ⟨g,rfl⟩; exact hg g
    have eq₂ : C2a.map (trPull e 2).toLinearMap = C2a := Submodule.eq_of_le_of_finrank_le hle (Submodule.equivMapOfInjective _ (trPull e 2).injective C2a).finrank_eq.le
    have eq₃ : C3a.map (trPull e 3).toLinearMap = C3a := by change (csucc C2a).map _ = _; rw [trPull_succ,eq₂]; rfl
    have eq₄ : C4a.map (trPull e 4).toLinearMap = C4a := by change (csucc C3a).map _ = _; rw [trPull_succ,eq₃]; rfl
    unfold RankTriple
    rw [trPull_rank e C2a z,trPull_rank e C3a z,trPull_rank e C4a z,eq₂,eq₃,eq₄]
end
end E6Sp4InstantonComplex
