import Lemmas.SplitGamma
namespace Spin10InstantonComplex
noncomputable section

def weightDiag (d : CV) (k : ℕ) : CF k →ₗ[ℂ] CF k where
  toFun w t := (∏ i, d (t.val i)) * w t
  map_add' u v := by ext t; simp [mul_add]
  map_smul' c w := by ext t; simp [mul_left_comm]

theorem weightDiag_cwedge (d z : CV) (k : ℕ) (w : CF k) :
  weightDiag d (k+1) (cwedge k z w) = cwedge k (fun j => d j * z j) (weightDiag d k w) := by
  ext t
  simp only [weightDiag, cwedge, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Fin.prod_univ_succAbove (fun i => d (t.val i)) j]
  simp only [Function.comp_apply]
  ring

theorem weightDiag_inj (d : CV) (hd : ∀ j, d j ≠ 0) (k : ℕ) : Function.Injective (weightDiag d k) := by
  intro u v h
  ext t
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.mpr (fun i _ => hd (t.val i))) (congrFun h t)

theorem weightDiag_tail (d : CV) (h : ∀ w ∈ splitTwo, weightDiag d 2 w ∈ splitTwo) (n : ℕ) : ∀ w ∈ splitTail n, weightDiag d (n+2) w ∈ splitTail n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    change splitTail (n+1) ≤ (splitTail (n+1)).comap (weightDiag d (n+1+2))
    rw [splitTail, Submodule.span_le]
    rintro _ ⟨z, w, hw, rfl⟩
    apply Submodule.subset_span
    exact ⟨fun j => d j * z j, weightDiag d (n+2) w, ih _ hw, weightDiag_cwedge ..⟩

theorem splitGrow_diag_of_two (d : CV) (hd : ∀ j, d j ≠ 0) (h : ∀ w ∈ splitTwo, weightDiag d 2 w ∈ splitTwo) (k : ℕ) (z : CV) : splitGrow k (fun j => d j * z j) = splitGrow k z := by
  let E (i : ℕ) := LinearEquiv.ofBijective (weightDiag d i) ⟨weightDiag_inj d hd i, LinearMap.injective_iff_surjective.mp (weightDiag_inj d hd i)⟩
  have he (i : ℕ) (S : Submodule ℂ (CF i)) : Module.finrank ℂ (S.map (weightDiag d i)) = Module.finrank ℂ S := (E i).finrank_map_eq S
  have hi (i : ℕ) : (splitIdeal i).map (weightDiag d i) = splitIdeal i := by
    apply Submodule.eq_of_le_of_finrank_le _ (he _ _).ge
    apply Submodule.map_le_iff_le_comap.mpr
    cases i with
    | zero => exact bot_le
    | succ i => cases i with
      | zero => exact bot_le
      | succ i => exact weightDiag_tail d h i
  have hm : (weightDiag d (k+1)).comp (cwedge k z) = (cwedge k (fun j => d j * z j)).comp (weightDiag d k) := LinearMap.ext (fun w => weightDiag_cwedge d z k w)
  have hr : ((cwedge k z).range).map (weightDiag d (k+1)) = (cwedge k (fun j => d j * z j)).range := by
    rw [← LinearMap.range_comp, hm]
    exact LinearMap.range_comp_of_range_eq_top _ ((LinearMap.range_eq_top (f := weightDiag d k)).mpr (E k).surjective)
  have ha : (splitAug k z).map (weightDiag d (k+1)) = splitAug k (fun j => d j * z j) := by rw [splitAug, Submodule.map_sup, hi, hr]; rfl
  unfold splitGrow
  rw [← ha, he]
end
end Spin10InstantonComplex
