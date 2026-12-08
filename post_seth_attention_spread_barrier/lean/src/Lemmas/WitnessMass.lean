import Lemmas.WitnessNodes

open Finset

namespace SBWitnessMass

private def b (i : ℕ) := 1+16*i^2
private lemma binj : Function.Injective b := by
  intro i j h
  apply (pow_left_inj₀ (Nat.zero_le i) (Nat.zero_le j) (by decide : 2 ≠ 0)).mp
  unfold b at h
  omega
private lemma bpos (i : ℕ) : 0 < b i := by simp [b]
private lemma bcast (i : ℕ) : (b i:ℝ) = 1+16*(i:ℝ)^2 := by simp [b]
private lemma notzero (s : Finset ℕ) : 0 ∉ s.image b := by
  rintro h
  obtain ⟨i, _, hi⟩ := mem_image.mp h
  exact (bpos i).ne' hi
private lemma origin (m : ℕ) : sbRaw m 0 = (∏ i ∈ range (sbDegree m), (b i:ℝ))⁻¹ := by
  have hm : 0 ∈ sbNodes m := mem_insert_self ..
  simp only [sbRaw, ite_eq_left hm, Nat.cast_zero, zero_sub, Finset.prod_neg]
  change (-1:ℝ)^(sbDegree m) / ((-1:ℝ)^((insert 0 ((range (sbDegree m)).image b)).erase 0).card * ∏ u ∈ (insert 0 ((range (sbDegree m)).image b)).erase 0, (u:ℝ)) = _
  rw [erase_insert (notzero _), card_image_of_injective _ binj, card_range, prod_image binj.injOn]
  field_simp
private lemma nodeabs (m i : ℕ) (hi : i ∈ range (sbDegree m)) : |sbRaw m (b i)| = ((b i:ℝ) * ∏ j ∈ (range (sbDegree m)).erase i, |(b i:ℝ)-(b j:ℝ)|)⁻¹ := by
  have hm : b i ∈ sbNodes m := mem_insert_of_mem (mem_image_of_mem _ hi)
  have he : (((range (sbDegree m)).image b).erase (b i)) = ((range (sbDegree m)).erase i).image b := by
    ext x
    simp only [mem_erase, mem_image]
    constructor
    · rintro ⟨hn, j, hj, rfl⟩
      exact ⟨j, ⟨fun h => hn (congrArg b h), hj⟩, rfl⟩
    · rintro ⟨j, ⟨hn,hj⟩, rfl⟩
      exact ⟨hn ∘ (fun h => binj h), j, hj, rfl⟩
  have h0 : (0:ℕ) ≠ b i := (bpos i).ne
  have hbi : (0:ℝ) ≤ b i := by positivity
  simp only [sbRaw, ite_eq_left hm, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_div, Finset.abs_prod]
  change (∏ u ∈ (insert 0 ((range (sbDegree m)).image b)).erase (b i), |(b i:ℝ)-(u:ℝ)|)⁻¹ = _
  rw [erase_insert_of_ne h0, he, prod_insert (notzero _), prod_image binj.injOn]
  simp [abs_of_nonneg hbi]

private noncomputable def F (n : ℕ) : ℝ := n.factorial
private lemma Fs (n : ℕ) : F (n+1) = ((n:ℝ)+1)*F n := by simp [F, Nat.factorial_succ]
private lemma Fpos (n : ℕ) : 0 < F n := by unfold F; positivity
private lemma diffprod (i s : ℕ) : ∏ j ∈ (range (i+s+1)).erase i, |(i:ℝ)-j| = F i * F s := by
  induction s with
  | zero =>
    simp only [Nat.add_zero, range_add_one, erase_insert (Finset.notMem_range_self)]
    have he : ∏ j ∈ range i, |(i:ℝ)-j| = ∏ j ∈ range i, ((i-1-j+1 : ℕ):ℝ) := by
      apply prod_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      have h : i-1-j+1+j = i := by omega
      have hr : ((i-1-j+1:ℕ):ℝ) + j = i := by exact_mod_cast h
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj'.le))]
      linarith
    rw [he, prod_range_reflect (fun j => ((j+1:ℕ):ℝ)), ← Nat.cast_prod, prod_range_add_one_eq_factorial]
    simp [F]
  | succ s ih =>
    change ∏ j ∈ (range ((i+s+1)+1)).erase i, |(i:ℝ)-j| = F i * F (s+1)
    rw [range_add_one, erase_insert_of_ne (by omega : i+s+1 ≠ i), prod_insert (by simp), ih, Fs]
    push_cast
    rw [abs_of_nonpos (by linarith [show 0 ≤ (s:ℝ) by positivity])]
    ring
private lemma plusprod (i r : ℕ) : (∏ j ∈ range (r+1), ((i:ℝ)+j)) * F i = (i:ℝ) * F (i+r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    change (∏ j ∈ range ((r+1)+1), ((i:ℝ)+j)) * F i = (i:ℝ) * F ((i+r)+1)
    rw [prod_range_succ, Fs (i+r)]
    push_cast
    linear_combination ((i:ℝ)+r+1)*ih
private lemma Fcross (s t k : ℕ) (h : s ≤ t) : F (s+k)*F t ≤ F (t+k)*F s := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    change F ((s+k)+1)*F t ≤ F ((t+k)+1)*F s
    rw [Fs,Fs]; push_cast
    have h' : (s:ℝ)+k+1 ≤ t+k+1 := by exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_right h k) 1
    calc
      _ = ((s:ℝ)+k+1)*(F (s+k)*F t) := by ring
      _ ≤ ((t:ℝ)+k+1)*(F (t+k)*F s) := mul_le_mul h' ih (mul_nonneg (Fpos _).le (Fpos _).le) (by positivity)
      _ = _ := by ring
private lemma factorialBound (i r : ℕ) (hi : i ≤ r) : F r ^2 ≤ F (r-i)*F (i+r) := by
  have h := Fcross (r-i) r i (by omega)
  simpa [Nat.sub_add_cancel hi, Nat.add_comm r i, pow_two, mul_comm] using h

private noncomputable def A (r : ℕ) : ℝ := 16^r*(F r)^2
private lemma Apos (r : ℕ) : 0 < A r := by have := Fpos r; unfold A; positivity
private noncomputable def B (r : ℕ) : ℝ := ∏ j ∈ range r, (b (j+1):ℝ)
private lemma Bpos (r : ℕ) : 0 < B r := prod_pos (fun j _ => by rw [bcast]; positivity)
private lemma As (r : ℕ) : A (r+1) = 16*((r:ℝ)+1)^2 * A r := by simp only [A, pow_succ, Fs]; ring
private lemma Bs (r : ℕ) : B (r+1) = B r * (1+16*((r:ℝ)+1)^2) := by simp [B, prod_range_succ, bcast]
private lemma Bbound (r : ℕ) : 7*((r:ℝ)+1)*B r ≤ (8*(r:ℝ)+7)*A r := by
  induction r with
  | zero => norm_num [A,B,F]
  | succ r ih =>
    rw [As,Bs]; push_cast
    have hp : (0:ℝ) ≤ r := by positivity
    have h : (8*(r:ℝ)+7)*((r:ℝ)+2)*(1+16*((r:ℝ)+1)^2) ≤ (8*((r:ℝ)+1)+7)*16*((r:ℝ)+1)^2*((r:ℝ)+1) := by nlinarith [sq_nonneg (r:ℝ)]
    have ha := mul_le_mul_of_nonneg_right h (Apos r).le
    have hb := mul_le_mul_of_nonneg_right ih (show 0 ≤ ((r:ℝ)+2)*(1+16*((r:ℝ)+1)^2) by positivity)
    apply le_of_mul_le_mul_right (a := (r:ℝ)+1) _ (by positivity)
    nlinarith only [ha,hb]
private lemma recip_bound (r : ℕ) : (A r)⁻¹ ≤ (8/7)*(B r)⁻¹ := by
  have h := Bbound r
  have hh : 7*B r ≤ 8*A r := by
    apply le_of_mul_le_mul_right (a := (r:ℝ)+1) _ (by positivity)
    nlinarith only [h, Apos r]
  rw [← one_div, ← one_div]
  field_simp [Apos r, Bpos r]
  linarith
private lemma telesc (r : ℕ) : ∑ j ∈ range r, (2:ℝ)/(b (j+1):ℝ) ≤ (1/4)*(1-1/((r:ℝ)+1)) := by
  induction r with
  | zero => norm_num
  | succ r ih =>
    rw [sum_range_succ,bcast]; push_cast
    refine le_trans (add_le_add ih (le_refl _)) ?_
    have hpos : (0:ℝ) ≤ r := by positivity
    field_simp
    nlinarith [sq_nonneg (r:ℝ)]

private noncomputable def den (r i : ℕ) : ℝ := (b i:ℝ) * ∏ j ∈ (range (r+1)).erase i, |(b i:ℝ)-(b j:ℝ)|
private lemma den_eq (r i : ℕ) (hi : i ≤ r) : den r i = (b i:ℝ)*16^r*((∏ j ∈ (range (r+1)).erase i, |(i:ℝ)-j|) * ∏ j ∈ (range (r+1)).erase i, ((i:ℝ)+j)) := by
  have h (j : ℕ) : |(b i:ℝ)-(b j:ℝ)| = 16*(|(i:ℝ)-j| * ((i:ℝ)+j)) := by
    rw [bcast,bcast,show (1+16*(i:ℝ)^2)-(1+16*(j:ℝ)^2)=16*((i:ℝ)-j)*((i:ℝ)+j) by ring, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (i:ℝ)+j)]
    norm_num; ring
  have hc : ((range (r+1)).erase i).card = r := by simp [card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hi))]
  simp only [den,h,prod_mul_distrib,prod_const,hc]
  ring
private lemma den_double (r i : ℕ) (hi0 : 0 < i) (hi : i ≤ r) : 2*den r i = (b i:ℝ)*16^r*F (r-i)*F (i+r) := by
  have he := Finset.prod_erase_mul (range (r+1)) (fun j : ℕ => ((i:ℝ)+j)) (mem_range.mpr (Nat.lt_succ_of_le hi))
  have he' := plusprod i r
  rw [← he] at he'
  have hcancel : (∏ j ∈ (range (r+1)).erase i, ((i:ℝ)+j)) * 2 * F i = F (i+r) := by
    have hpos : (0:ℝ) < i := by exact_mod_cast hi0
    apply (mul_left_cancel₀ hpos.ne' (a := (i:ℝ)))
    linear_combination he'
  have diff := diffprod i (r-i)
  rw [show i+(r-i)=r by omega] at diff
  rw [den_eq r i hi, diff, ← hcancel]
  ring
private lemma den_zero (r : ℕ) : den r 0 = A r := by
  have h := diffprod 0 r
  simp only [Nat.zero_add, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast, F, Nat.factorial_zero, Nat.cast_one, one_mul] at h
  rw [den_eq r 0 (Nat.zero_le r)]
  simp [b, A, F, h, pow_two]
private lemma den_tail (r i : ℕ) (hi0 : 0 < i) (hi : i ≤ r) : (den r i)⁻¹ ≤ 2/(b i:ℝ) * (A r)⁻¹ := by
  have hp : (0:ℝ) < b i := by exact_mod_cast bpos i
  have hh := den_double r i hi0 hi
  have hfac := factorialBound i r hi
  have hl : (b i:ℝ)*A r ≤ 2*den r i := by
    rw [hh,A]
    nlinarith only [mul_le_mul_of_nonneg_left hfac (show 0 ≤ (b i:ℝ)*16^r by positivity)]
  have hd : 0 < den r i := by nlinarith only [hl, mul_pos hp (Apos r)]
  field_simp [hd,hp,Apos r]
  linarith

end SBWitnessMass

open SBWitnessMass in
theorem sb_witness_mass {m : ℕ} (hm : 1 ≤ m) : let Z := ∑ t ∈ Finset.range (m+1), |sbRaw m t|; 0 < Z ∧ (7/17 : ℝ)*Z ≤ sbRaw m 0 := by
  dsimp only
  let r := Nat.sqrt ((m-1)/16)
  have ho : sbRaw m 0 = (B r)⁻¹ := by
    rw [origin]
    change (∏ j ∈ range (r+1), (b j:ℝ))⁻¹ = _
    rw [prod_range_succ']; simp [b,B]
  have hB := Bpos r
  have hA := Apos r
  have hBp : 0 < (B r)⁻¹ := inv_pos.mpr hB
  have hs : sbNodes m ⊆ range (m+1) := fun t ht => mem_range.mpr (Nat.lt_succ_of_le ((sb_witness_nodes hm).2.1 t ht))
  have Z : ∑ t ∈ range (m+1), |sbRaw m t| = (B r)⁻¹ + (A r)⁻¹ + ∑ j ∈ range r, (den r (j+1))⁻¹ := by
    calc
      _ = ∑ t ∈ sbNodes m, |sbRaw m t| := (sum_subset hs (fun t _ ht => by simp [sbRaw, ht])).symm
      _ = |sbRaw m 0| + ∑ i ∈ range (r+1), |sbRaw m (b i)| := by
        change ∑ t ∈ insert 0 ((range (r+1)).image b), |sbRaw m t| = _
        rw [sum_insert (notzero _), sum_image binj.injOn]
      _ = (B r)⁻¹ + ∑ i ∈ range (r+1), (den r i)⁻¹ := by
        rw [ho, abs_of_pos hBp]; congr 1
        exact sum_congr rfl (fun i hi => nodeabs m i hi)
      _ = _ := by rw [sum_range_succ', den_zero]; ring
  have hsum : ∑ j ∈ range r, (den r (j+1))⁻¹ ≤ (1/4)*(A r)⁻¹ := by
    calc
      _ ≤ ∑ j ∈ range r, 2/(b (j+1):ℝ) * (A r)⁻¹ := sum_le_sum (fun j hj => den_tail _ _ (by omega) (mem_range.mp hj))
      _ = (∑ j ∈ range r, 2/(b (j+1):ℝ)) * (A r)⁻¹ := (sum_mul ..).symm
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hA.le)
        have := telesc r
        have : 0 ≤ 1/((r:ℝ)+1) := by positivity
        linarith
  constructor
  · have h := single_le_sum (f := fun t => |sbRaw m t|) (fun _ _ => abs_nonneg _) (show 0 ∈ range (m+1) by simp)
    rw [ho, abs_of_pos hBp] at h
    exact hBp.trans_le h
  · rw [Z,ho]
    linarith only [hsum,recip_bound r]
