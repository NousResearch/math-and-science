import Lemmas.PencilTransport
namespace E6InstantonComplex
noncomputable section
private abbrev rb := (EuclideanSpace.basisFun (Fin 54) ℝ).toBasis.baseChange ℂ
private lemma rb_apply (j : Fin 54) : rb j = pencilReal (eVec j) := by simp [rb,pencilReal,eVec]
private def mz (j : Fin 27) : PencilC V := pencilReal (eVec (j.castAdd 27)) + Complex.I • pencilReal (eVec (j.natAdd 27))
private def mb (j : Fin 27) : PencilC V := pencilReal (eVec (j.castAdd 27)) - Complex.I • pencilReal (eVec (j.natAdd 27))
def highestMixedAxis (k : Fin 54) : PencilC V := Fin.addCases (motive := fun _ => PencilC V) mz mb k
private lemma mleft (j : Fin 27) : highestMixedAxis (j.castAdd 27) = mz j := Fin.addCases_left ..
private lemma mright (j : Fin 27) : highestMixedAxis (j.natAdd 27) = mb j := Fin.addCases_right ..
def highestWeight (k : Fin 54) : ℤ := if k.val=0 then 2 else if k.val<11 then 0 else if k.val<27 then 1 else if k.val=27 then -2 else if k.val<38 then 0 else -1
lemma highestWeight_top : ∀ k : Fin 54, highestWeight k = 2 ↔ k = 0 := by decide
lemma highestWeight_wall : ∀ j : Fin 53, highestWeight j.succ ≤ 1 := by decide
lemma highestWeight_pair (t : IncTuple 2) : -3 ≤ highestWeight (t.val 0) + highestWeight (t.val 1) ∧ highestWeight (t.val 0) + highestWeight (t.val 1) ≤ 3 := by
  have h : (t.val 0).val < (t.val 1).val := t.property (show (0:Fin 2) < 1 by decide)
  simp only [highestWeight]; split_ifs <;> omega
private lemma mixed_span : Submodule.span ℂ (Set.range highestMixedAxis) = ⊤ := by
  let S := Submodule.span ℂ (Set.range highestMixedAxis)
  have hz (j : Fin 27) : mz j ∈ S := by rw [← mleft]; exact Submodule.subset_span ⟨_,rfl⟩
  have hb (j : Fin 27) : mb j ∈ S := by rw [← mright]; exact Submodule.subset_span ⟨_,rfl⟩
  have axes (k : Fin 54) : rb k ∈ S := by
    rw [rb_apply]; induction k using Fin.addCases (m:=27) (n:=27) with
    | left j =>
      have eq : (1/2:ℂ) • (mz j + mb j) = pencilReal (eVec (j.castAdd 27)) := by unfold mz mb; module
      rw [← eq]; exact S.smul_mem _ (S.add_mem (hz j) (hb j))
    | right j =>
      have eq : (-Complex.I/2) • (mz j - mb j) = pencilReal (eVec (j.natAdd 27)) := by
        unfold mz mb; rw [add_sub_sub_cancel,← two_smul ℂ,smul_smul,smul_smul]; norm_num [Complex.I_sq]
      rw [← eq]; exact S.smul_mem _ (S.sub_mem (hz j) (hb j))
  exact top_unique (rb.span_eq ▸ Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact axes j))
private lemma evTop (k : Fin 54) : pencilTop (pencilReal (eVec k)) = ((if k=0 then 1 else 0) - Complex.I * (if k=27 then 1 else 0)) / (Real.sqrt 2 : ℂ) := by
  rw [pencilTop_real]; unfold chartValue; rw [Finset.sum_eq_single 0]
  · simp [chartColumn,eVec,eq_comm]; split_ifs <;> norm_num
  · intro j _ hj; simp [chartColumn,hj]
  · simp
private lemma highestTop_axis (k : Fin 54) (hk : k ≠ 0) : pencilTop (highestMixedAxis k) = 0 := by
  have hs : ∀ i : Fin 27, i ≠ 0 → i.castAdd 27 ≠ (0:Fin 54) ∧ i.castAdd 27 ≠ (27:Fin 54) ∧ i.natAdd 27 ≠ (0:Fin 54) ∧ i.natAdd 27 ≠ (27:Fin 54) := by decide
  induction k using Fin.addCases (m:=27) (n:=27) with
  | left j =>
    have hj : j ≠ 0 := by rintro rfl; exact hk rfl
    obtain ⟨a,b,c,d⟩ := hs j hj
    rw [mleft]; simp only [mz,map_add,map_smul,evTop,smul_eq_mul,ite_cond_eq_false _ _ (eq_false a),ite_cond_eq_false _ _ (eq_false b),ite_cond_eq_false _ _ (eq_false c),ite_cond_eq_false _ _ (eq_false d)]; simp
  | right j =>
    rw [mright]; simp only [mb,map_sub,map_smul,evTop,smul_eq_mul]; by_cases hj : j=0
    · subst j; norm_num [← mul_div_assoc,Complex.I_sq]
    · obtain ⟨a,b,c,d⟩ := hs j hj; simp only [if_neg a,if_neg b,if_neg c,if_neg d]; simp
lemma highestMixedZero : pencilAlpha = ((Real.sqrt 2 : ℂ)/2) • highestMixedAxis 0 := rfl
/-- The non-highest 53 holomorphic and antiholomorphic axes span the frozen wall exactly. -/
theorem highestWallAxes : Submodule.span ℂ (Set.range (fun j : Fin 53 => highestMixedAxis j.succ)) = pencilTop.ker := by
  let S := Submodule.span ℂ (Set.range (fun j : Fin 53 => highestMixedAxis j.succ))
  let P : PencilC V →ₗ[ℂ] PencilC V := LinearMap.id - pencilTop.smulRight pencilAlpha
  have pz (z : PencilC V) : P z = z - pencilTop z • pencilAlpha := rfl
  have hid (z : PencilC V) (hz : z ∈ pencilTop.ker) : P z = z := by simp [pz,LinearMap.mem_ker.mp hz]
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨j,rfl⟩; exact highestTop_axis _ j.succ_ne_zero
  · intro z hz
    have H : Submodule.span ℂ (Set.range highestMixedAxis) ≤ S.comap P := by
      apply Submodule.span_le.mpr; rintro _ ⟨j,rfl⟩; change P _ ∈ S
      cases j using Fin.cases with
      | zero =>
        have h : P pencilAlpha = 0 := by simp [pz]
        rw [highestMixedZero,map_smul] at h
        have hs : (Real.sqrt 2 : ℂ)/2 ≠ 0 := by norm_num
        rw [(smul_eq_zero.mp h).resolve_left hs]; exact S.zero_mem
      | succ j => rw [hid _ (highestTop_axis _ j.succ_ne_zero)]; exact Submodule.subset_span ⟨j,rfl⟩
    rw [mixed_span] at H
    exact hid z hz ▸ H (show z ∈ (⊤ : Submodule ℂ (PencilC V)) from trivial)
end
end E6InstantonComplex
