import Lemmas.AlternatingCoordinates
namespace E8So16InstantonComplex
noncomputable section
abbrev csBasis := Pi.basisFun ℂ (Fin 128)
def pullOne (e : CV ≃ₗ[ℂ] CV) (x : CV) : CV := fun i => (csBasis.constr ℂ x) (e (csBasis i))
def pullForms (e : CV ≃ₗ[ℂ] CV) (k : ℕ) : CF k ≃ₗ[ℂ] CF k := ((altCoords k).symm.trans (AlternatingMap.domLCongr ℂ ℂ (Fin k) ℂ e.symm)).trans (altCoords k)
private lemma pullAlt (k : ℕ) (e : CV ≃ₗ[ℂ] CV) (p : CV →ₗ[ℂ] ℂ) (f : CAlt k) : (altWedge p f).compLinearMap e.toLinearMap = altWedge (p.comp e.toLinearMap) (f.compLinearMap e.toLinearMap) := by
  ext v
  simp only [AlternatingMap.compLinearMap_apply,altWedge,AlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro j _
  rfl
lemma pullForms_wedge (k : ℕ) (e : CV ≃ₗ[ℂ] CV) (x : CV) (v : CF k) : pullForms e (k+1) (cwedge k x v) = cwedge k (pullOne e x) (pullForms e k v) := by
  let p := csBasis.constr ℂ x
  let f := (altCoords k).symm v
  have h : altCoords (k+1) (altWedge p f) = cwedge k x v := by rw [altCoords_wedge]; simp only [p,f,Module.Basis.constr_basis,LinearEquiv.apply_symm_apply,csBasis]
  rw [← h]
  change altCoords (k+1) (((altCoords (k+1)).symm (altCoords (k+1) (altWedge p f))).compLinearMap e.toLinearMap) = _
  rw [LinearEquiv.symm_apply_apply,pullAlt,altCoords_wedge]
  rfl
private lemma pullOne_surj (e : CV ≃ₗ[ℂ] CV) : Function.Surjective (pullOne e) := by
  intro x
  let p := csBasis.constr ℂ x
  let q := p.comp e.symm.toLinearMap
  let y := (csBasis.constr ℂ).symm q
  refine ⟨y,?_⟩
  funext i; unfold pullOne
  change (csBasis.constr ℂ) ((csBasis.constr ℂ).symm q) _ = _
  rw [LinearEquiv.apply_symm_apply]
  change p (e.symm (e (csBasis i))) = _
  rw [e.symm_apply_apply]; exact csBasis.constr_basis ℂ _ _
lemma pullForms_ideal (e : CV ≃ₗ[ℂ] CV) (h2 : (splitIdeal 2).map (pullForms e 2).toLinearMap = splitIdeal 2) : ∀ k, (splitIdeal k).map (pullForms e k).toLinearMap = splitIdeal k
  | 0 => by change Submodule.map _ ⊥ = ⊥; exact Submodule.map_bot _
  | 1 => by change Submodule.map _ ⊥ = ⊥; exact Submodule.map_bot _
  | 2 => h2
  | n+3 => by
    have ih := pullForms_ideal e h2 (n+2)
    change (Submodule.span ℂ _).map _ = Submodule.span ℂ _
    rw [Submodule.map_span]
    apply congrArg (Submodule.span ℂ)
    apply Set.ext; intro z; constructor
    · rintro ⟨_,⟨x,u,hu,rfl⟩,rfl⟩
      exact ⟨pullOne e x,pullForms e _ u,ih ▸ Submodule.mem_map_of_mem hu,(pullForms_wedge _ e x u)⟩
    · rintro ⟨y,v,hv,rfl⟩
      obtain ⟨x,rfl⟩ := pullOne_surj e y
      rw [← ih] at hv
      obtain ⟨u,hu,rfl⟩ := hv
      exact ⟨_,⟨x,u,hu,rfl⟩,pullForms_wedge _ e x u⟩
lemma pullForms_rank (k : ℕ) (e : CV ≃ₗ[ℂ] CV) (x : CV) (h2 : (splitIdeal 2).map (pullForms e 2).toLinearMap = splitIdeal 2) : splitRank k (pullOne e x) = splitRank k x := by
  let E := pullForms e (k+1)
  have R : (LinearMap.range (cwedge k x)).map E.toLinearMap = LinearMap.range (cwedge k (pullOne e x)) := by
    ext z
    constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩; exact ⟨pullForms e k u, (pullForms_wedge k e x u).symm⟩
    · rintro ⟨u,rfl⟩; obtain ⟨v,rfl⟩ := (pullForms e k).surjective u
      exact ⟨_,⟨v,rfl⟩,pullForms_wedge _ e x v⟩
  have H := E.finrank_map_eq (splitIdeal (k+1) ⊔ LinearMap.range (cwedge k x))
  rw [Submodule.map_sup,R,show (splitIdeal (k+1)).map E.toLinearMap = _ from pullForms_ideal e h2 _] at H
  unfold splitRank; rw [H]
end
end E8So16InstantonComplex
