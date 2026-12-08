import Lemmas.WedgeRange
import Lemmas.EraseDim
namespace F4Sp3Sp1InstantonComplex
private lemma rankMapKer {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W] (S : Submodule ℂ V) (f : V →ₗ[ℂ] W) : Module.finrank ℂ (S.map f) + Module.finrank ℂ (S ⊓ f.ker : Submodule ℂ V) = Module.finrank ℂ S := by
  have h := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at h
  have h' := (Submodule.equivMapOfInjective S.subtype S.subtype_injective (f.ker.comap S.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype] at h'; omega
theorem hyperplane_rank {k : ℕ} (S : Submodule ℂ (CF (k+1))) (i : Fin 28) : cRank S (Pi.single i 1) + Module.finrank ℂ S = Nat.choose 27 k + Module.finrank ℂ (S.map (erase i)) := by
  have h₁ := rankMapKer (LinearMap.range (cwedge (k:=k) (Pi.single i (1:ℂ)))) S.mkQ
  have h₂ := rankMapKer S (erase (k:=k+1) i)
  rw [Submodule.ker_mkQ,wedge_range_erase,inf_comm] at h₁
  unfold cRank; rw [LinearMap.range_comp,wedge_range_erase]
  rw [erase_kernel_dim] at h₁
  omega
end F4Sp3Sp1InstantonComplex
