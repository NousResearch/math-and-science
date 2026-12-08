import Lemmas.ExtIdeal
import Lemmas.ProjectedRank
import Lemmas.AxisCokernel
namespace E8So16InstantonComplex
noncomputable section
open Module LinearMap
lemma d1_rank_ideal_alt (x : V) : finrank ℝ (range (d1 x)) = finrank ℝ ↥(so16Subspace ⊔ range (wedge1 (k:=1) x)) - finrank ℝ so16Subspace := by
  let T := wedge1 (k:=1) x
  let P := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2)
  have H := projected_rank_formula (⊥ : Submodule ℝ (Form 1)) so16Subspace T (by rintro a rfl; simp)
  have h : range ((P.comp T).comp ((⊥ : Submodule ℝ (Form 1))ᗮ).subtype) = range (P.comp T) := by rw [range_comp,Submodule.range_subtype,Submodule.bot_orthogonal_eq_top,Submodule.map_top]
  rw [← H]; exact congrArg (fun A : Submodule ℝ Q2 => finrank ℝ A) h.symm
lemma splitRealRankTransport {k} (e : CV ≃ₗ[ℂ] CV) (A : Submodule ℝ (Form (k+1))) (hA : (splitIdeal (k+1)).map (pullForms e (k+1)).toLinearMap = extSpace A) (y : CV) (x : V) (hy : pullOne e y = castTuple x) : finrank ℝ ↥(A ⊔ range (wedge1 (k:=k) x)) - finrank ℝ A = splitRank k y := by
  let E := pullForms e (k+1)
  have hr : (range (cwedge k y)).map E.toLinearMap = range (cwedge k (castTuple x)) := by
    ext z; constructor
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩; refine ⟨pullForms e k u,?_⟩; change cwedge k (castTuple x) _ = pullForms e _ _; rw [pullForms_wedge,hy]
    · rintro ⟨u,rfl⟩; obtain ⟨v,rfl⟩ := (pullForms e k).surjective u
      refine ⟨_,⟨v,rfl⟩,?_⟩; change pullForms e _ _ = _; rw [pullForms_wedge,hy]
  have h1 := E.finrank_map_eq (splitIdeal (k+1) ⊔ range (cwedge k y))
  have h2 := E.finrank_map_eq (splitIdeal (k+1))
  change (splitIdeal (k+1)).map E.toLinearMap = _ at hA
  rw [Submodule.map_sup,hA,hr,← extSpace_range (wedge1 (k:=k) x) _ (castTuple_wedge x),← extSpace_sup,extSpace_finrank] at h1
  rw [hA,extSpace_finrank] at h2
  exact congrArg₂ Nat.sub h1 h2
lemma real_split_of_pull_two (e : CV ≃ₗ[ℂ] CV) (h2 : (splitIdeal 2).map (pullForms e 2).toLinearMap = Submodule.span ℂ (Set.range (fun g : Fin 120 => fun t : IncTuple 2 => (so16Entry g (t.1 0) (t.1 1) : ℂ)))) : SplitBridge := by
  rw [← extSpace_so16] at h2
  have h3 : (splitIdeal 3).map (pullForms e 3).toLinearMap = extSpace W3 := pullStep_real e _ _ h2
  have h4 : (splitIdeal 4).map (pullForms e 4).toLinearMap = extSpace W4 := pullStep_real e _ _ h3
  have h1 : (splitIdeal 1).map (pullForms e 1).toLinearMap = extSpace (⊥ : Submodule ℝ (Form 1)) := by rw [extSpace_bot]; exact Submodule.map_bot _
  let f (x : V) := pullOne e.symm (castTuple x)
  have hf (x : V) : pullOne e (f x) = castTuple x := pullOne_inverse e _
  have dim_eq {k} {A : Submodule ℝ (Form k)} (H : (splitIdeal k).map (pullForms e k).toLinearMap = extSpace A) : finrank ℝ A = idealDim k false := by
    have H' := (pullForms e k).finrank_map_eq (splitIdeal k)
    rw [H,extSpace_finrank] at H'; rwa [ideal_full]
  refine ⟨dim_eq h2,dim_eq h3,f,?_,?_⟩
  · intro x hx hz; have H := hf x; rw [hz,show pullOne e 0 = 0 by ext i; simp [pullOne]] at H
    exact hx <| by ext i; exact congrArg Complex.re (congrFun H.symm i)
  · intro x
    refine ⟨?_,(d1_rank_ideal_alt x).trans (splitRealRankTransport e _ h2 _ _ (hf x)), (d2_rank_ideal x).trans (splitRealRankTransport e _ h3 _ _ (hf x)), (d3_rank_ideal x).trans (splitRealRankTransport e _ h4 _ _ (hf x))⟩
    have h := splitRealRankTransport (k:=0) e _ h1 _ _ (hf x)
    rw [bot_sup_eq,finrank_bot,Nat.sub_zero] at h
    exact h
end
end E8So16InstantonComplex
