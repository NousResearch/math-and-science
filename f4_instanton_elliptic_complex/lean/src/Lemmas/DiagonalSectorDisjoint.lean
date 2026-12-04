import Lemmas.F4Projector
namespace F4InstantonComplex
open FrameCert
private def dsrow (p : IJ) := ((gb (ijGrade p)).map fun q => if q.1.val < 2 then |coeff p q| else 0).sum
private def goodGrade (h : ℕ) := (gb h).all (fun p => decide (p.1.val < 2 → dsrow p ≤ 6))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem dsgood : ∀ h : Fin 32, goodGrade h.val = true := by intro h; fin_cases h <;> decide +kernel
private theorem dsbound (p : IncTuple 2) (hp : (p.val 0).val < 2) : (∑ q : IncTuple 2, if (q.val 0).val < 2 then |ratFrame p q| else 0) ≤ 6 := by
  let h : Fin 32 := ⟨grade p, by rw [grade_pair]; apply Nat.xor_lt_two_pow (n:=5) <;> unfold deg <;> split <;> omega⟩
  have hm : code p ∈ gb h.val := (gb_mem ..).mpr ⟨code_inc p,code_grade p⟩
  have HH := (of_decide_eq_true (List.all_eq_true.mp (dsgood h) (code p) hm)) hp
  unfold dsrow at HH
  rw [code_grade,gb_sum] at HH
  convert HH using 1
  apply Finset.sum_congr rfl; intro q _
  by_cases e : grade q = grade p
  · rw [if_pos e,code_coeff]; rfl
  · simp [e,rat_cross p q (Ne.symm e)]
private theorem dcoord_sum {k ι} [Fintype ι] (f : ι → Form k) (p : IncTuple k) : (∑ i, f i) p = ∑ i, f i p := by
  change (PiLp.proj 2 (fun _ : IncTuple k => ℝ) p : Form k →L[ℝ] ℝ) _ = _; rw [map_sum]; rfl
private theorem dscaled (x : Form 2) (hx : x ∈ f4Subspace) (p : IncTuple 2) : 12*(pairScale p*x p) = ∑ q : IncTuple 2, (ratFrame p q:ℝ)*(pairScale q*x q) := by
  classical
  have hh : frame2 x = (12 : ℝ) • x := by rw [frame_two]; change (12:ℝ) • (f4Subspace.starProjection x) = _; rw [Submodule.starProjection_eq_self_iff.mpr hx]
  have hxexp : x = ∑ q : IncTuple 2, x q • formUnit q := by ext r; rw [dcoord_sum]; simp [formUnit_apply]
  calc
    _ = pairScale p * (frame2 x p) := by rw [hh]; simp [mul_left_comm]
    _ = pairScale p * (∑ q : IncTuple 2, x q * frame2 (formUnit q) p) := by congr 1; conv_lhs => rw [hxexp,map_sum]; simp only [map_smul,dcoord_sum,PiLp.smul_apply,smul_eq_mul]
    _ = _ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; linear_combination x q * frame2_rat_entry p q
/-- The diagonal-supported coordinate sector has trivial intersection with the derivation forms. -/
theorem diagonal_sector_disjoint (x : Form 2) (hs : ∀ p : IncTuple 2, 2 ≤ (p.val 0).val → x p = 0) (hx : x ∈ f4Subspace) : x = 0 := by
  classical
  let y (p : IncTuple 2) := pairScale p*x p
  have hpos (p : IncTuple 2) : 0 < pairScale p := mul_pos (scale_pos _) (scale_pos _)
  by_contra hn
  obtain ⟨r, hr⟩ : ∃ r : IncTuple 2, x r ≠ 0 := by by_contra! H; exact hn (by ext r; exact H r)
  let _ : Nonempty (IncTuple 2) := ⟨r⟩
  obtain ⟨p,hp⟩ := Finite.exists_max (fun q : IncTuple 2 => |y q|)
  have mp : 0 < |y p| := lt_of_lt_of_le (abs_pos.mpr (mul_ne_zero (hpos r).ne' hr)) (hp r)
  have hp0 : (p.val 0).val < 2 := by by_contra! H; simp [y,hs p H] at mp
  have hb' : (∑ q : IncTuple 2, if (q.val 0).val < 2 then |(ratFrame p q:ℝ)| else 0) ≤ 6 := by
    have H := (Rat.cast_le (K := ℝ)).mpr (dsbound p hp0)
    simpa only [Rat.cast_sum,apply_ite,Rat.cast_abs,Rat.cast_zero,Rat.cast_ofNat] using H
  have HH : (12:ℝ)*|y p| ≤ 6*|y p| := calc
    _ = |∑ q : IncTuple 2, (ratFrame p q:ℝ)*y q| := by rw [← dscaled x hx p,abs_mul]; norm_num [y]
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ q : IncTuple 2, (if (q.val 0).val < 2 then |(ratFrame p q:ℝ)| else 0)*|y p| := by
      apply Finset.sum_le_sum; intro q _; rw [abs_mul]
      split_ifs with h
      · exact mul_le_mul_of_nonneg_left (hp q) (abs_nonneg _)
      · simp [y,hs q (by omega)]
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hb' (abs_nonneg _)
  linarith
end F4InstantonComplex
