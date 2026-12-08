import Lemmas.TrScalarRanks
import Lemmas.TrPullRank
namespace E6Sp4InstantonComplex
noncomputable section
theorem trTransportOfBase (e : CV ≃ₗ[ℂ] CV) (he : C2a.map (trPull e 2).toLinearMap = trComplexify sp4Subspace) : (Module.finrank ℝ sp4Subspace = Module.finrank ℂ C2a ∧ Module.finrank ℝ W3 = Module.finrank ℂ C3a) ∧ ∀ x : V, x ≠ 0 → ∃ z : CV, z ≠ 0 ∧ Module.finrank ℝ (d1 x).range = cRank C2a z ∧ Module.finrank ℝ (d2 x).range = cRank C3a z ∧ Module.finrank ℝ (d3 x).range = cRank C4a z := by
  have h3 : C3a.map (trPull e 3).toLinearMap = trComplexify W3 := by rw [C3a,trPull_succ,he,W3,trComplexify_succ]
  have h4 : C4a.map (trPull e 4).toLinearMap = trComplexify W4 := by rw [C4a,trPull_succ,h3,W4,trComplexify_succ]
  have dim {k : ℕ} (T : Submodule ℂ (CF k)) (S : Submodule ℝ (Form k)) (h : T.map (trPull e k).toLinearMap = trComplexify S) : Module.finrank ℝ S = Module.finrank ℂ T := by
    classical
    rw [trComplexify_finrank,←h]; exact (Submodule.equivMapOfInjective _ (trPull e k).injective _).finrank_eq.symm
  refine ⟨⟨dim _ _ he,dim _ _ h3⟩,?_⟩
  intro x hx
  obtain ⟨z,hz⟩ := (trPull1 e).surjective (trCast x)
  have nz : z ≠ 0 := by intro h; apply trCast_ne_zero hx; rw [←hz,h,map_zero]
  have h1 := trPull_rank e C2a z; have h2 := trPull_rank e C3a z; have h₃ := trPull_rank e C4a z
  rw [he,hz] at h1; rw [h3,hz] at h2; rw [h4,hz] at h₃
  obtain ⟨a,b,c⟩ := trScalarRanks x
  exact ⟨z,nz,a.trans h1.symm,b.trans h2.symm,c.trans h₃.symm⟩
end
end E6Sp4InstantonComplex
