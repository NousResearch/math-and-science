import Lemmas.HighestWedgeProjection
namespace E6InstantonComplex
noncomputable section
variable {X Y : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X] [AddCommGroup Y] [Module ℂ Y]
theorem gradeRankIncrement (P : X →ₗ[ℂ] Y) (A B : Submodule ℂ X) : Module.finrank ℂ ((A.map P).mkQ.comp (P.comp B.subtype)).range + Module.finrank ℂ (A ⊔ P.ker : Submodule ℂ X) = Module.finrank ℂ ((A ⊔ P.ker) ⊔ B : Submodule ℂ X) := by
  let f := (A.map P).mkQ.comp (P.comp B.subtype)
  change Module.finrank ℂ f.range + _ = _
  have hf : f.ker = (A ⊔ P.ker).comap B.subtype := by
    rw [show f = _ from rfl,LinearMap.ker_comp,Submodule.ker_mkQ]
    change ((A.map P).comap P).comap B.subtype = _
    rw [Submodule.comap_map_eq]
  have h := f.finrank_range_add_finrank_ker
  rw [hf,← Submodule.finrank_map_subtype_eq B,Submodule.map_comap_subtype] at h
  have t := (A ⊔ P.ker).finrank_sup_add_finrank_inf_eq B
  rw [inf_comm B] at h
  omega
end
end E6InstantonComplex
