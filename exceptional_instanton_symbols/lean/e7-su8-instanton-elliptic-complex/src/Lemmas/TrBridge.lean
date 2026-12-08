import Lemmas.TrScalarRanks
import Lemmas.TrPullRank
namespace E7Su8InstantonComplex
noncomputable section
def TrBase : Prop := ∃ e : TrCV ≃ₗ[ℂ] TrCV, (trComplexify su8Subspace).map (trPull e 2).toLinearMap = C2a
private theorem deg3 (e : TrCV ≃ₗ[ℂ] TrCV) (h : (trComplexify su8Subspace).map (trPull e 2).toLinearMap = C2a) : (trComplexify W3).map (trPull e 3).toLinearMap = C3a := by rw [W3,trComplexify_succ,trPull_succ,h]; rfl
private theorem trDim {k : ℕ} (e : TrCV ≃ₗ[ℂ] TrCV) (S : Submodule ℝ (Form k)) : Module.finrank ℝ S = Module.finrank ℂ ((trComplexify S).map (trPull e k).toLinearMap) := by
  classical
  exact (trComplexify_finrank S).trans (Submodule.equivMapOfInjective _ (trPull e k).injective _).finrank_eq
theorem trDimensionsOfBase (hb : TrBase) : Module.finrank ℝ su8Subspace = Module.finrank ℂ C2a ∧ Module.finrank ℝ W3 = Module.finrank ℂ C3a := by
  obtain ⟨e,h⟩ := hb
  exact ⟨(trDim e _).trans (congrArg (fun S : Submodule ℂ (CF 2) => Module.finrank ℂ S) h),(trDim e _).trans (congrArg (fun S : Submodule ℂ (CF 3) => Module.finrank ℂ S) (deg3 e h))⟩
theorem trTransportOfBase (hb : TrBase) (x : V) (hx : x ≠ 0) : ∃ z : Fin 70 → ℂ, z ≠ 0 ∧ Module.finrank ℝ (d1 x).range = cRank C2a z ∧ Module.finrank ℝ (d2 x).range = cRank C3a z ∧ Module.finrank ℝ (d3 x).range = cRank C4a z := by
  obtain ⟨e,h⟩ := hb
  have h3 := deg3 e h
  have h4 : (trComplexify W4).map (trPull e 4).toLinearMap = C4a := by rw [W4,trComplexify_succ,trPull_succ,h3]; rfl
  refine ⟨trPull1 e (trCast x), (trPull1 e).map_ne_zero_iff.mpr (trCast_ne_zero hx), ?_⟩
  obtain ⟨h1,h2,h₃⟩ := trScalarRanks x
  refine ⟨h1.trans ((trPull_rank e _ _).trans ?_),h2.trans ((trPull_rank e _ _).trans ?_),h₃.trans ((trPull_rank e _ _).trans ?_)⟩ <;> first | rw [h] | rw [h3] | rw [h4]
end
end E7Su8InstantonComplex
