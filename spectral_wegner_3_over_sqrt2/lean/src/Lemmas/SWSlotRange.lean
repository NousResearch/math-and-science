import Lemmas.SWBase
private theorem cd_real {x n : ℕ} (hn : 0 < n) : (x:ℝ) ≤ (swCd x n : ℕ)* (n:ℝ) := by
  have := Nat.lt_div_mul_add (a:=x+n-1) hn
  unfold swCd
  exact_mod_cast (show x ≤ ((x+n-1)/n)*n by omega)
theorem swSlotRange {L p k T d t s E : ℕ} (hL : 0 < L) (hT : 2*T < k) (ht : 1 ≤ t ∧ t ≤ T) (hs : 1 ≤ s ∧ s ≤ T) (hd : d+t+s ≤ k) (β : ℝ) (hb : β*L = p) (hβ : 0 ≤ β) (he : (E:ℝ) < β*d+((t:ℝ)+s)/2) : E < swA L k T p := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have hdk : (d:ℝ)+t+s ≤ k := by exact_mod_cast hd
  have hm := mul_le_mul_of_nonneg_left hdk hβ
  have hts : (t:ℝ)+s ≤ 2*T := by exact_mod_cast (show t+s ≤ 2*T by omega)
  have hts' : (2:ℝ) ≤ (t:ℝ)+s := by exact_mod_cast (show 2 ≤ t+s by omega)
  unfold swA
  split
  next h =>
    have heq : β ≤ 1/2 := by
      by_contra! h'
      have := mul_lt_mul_of_pos_right h' hl
      have hh : 2*(p:ℝ) ≤ L := by exact_mod_cast h
      linarith
    have H := cd_real (x:=p*(k-2*T)) hL
    have hsub : 2*T ≤ k := by omega
    push_cast [Nat.cast_sub hsub] at H
    have H' : β*((k:ℝ)-2*T) ≤ swCd (p*(k-2*T)) L := by
      apply (mul_le_mul_iff_left₀ hl).mp
      calc
        _ = (p:ℝ)*((k:ℝ)-2*T) := by rw [← hb]; ring
        _ ≤ _ := H
    exact_mod_cast (show (E:ℝ) < (swCd (p*(k-2*T)) L : ℝ)+T by nlinarith [mul_nonneg (sub_nonneg.mpr heq) (sub_nonneg.mpr hts)])
  next h =>
    have heq : 1/2 ≤ β := by
      by_contra! h'
      have := mul_lt_mul_of_pos_right h' hl
      have hh : (L:ℝ) < 2*p := by exact_mod_cast (show L < 2*p by omega)
      linarith
    have H := cd_real (x:=p*(k-2)) hL
    have hsub : 2 ≤ k := by omega
    push_cast [Nat.cast_sub hsub] at H
    have H' : β*((k:ℝ)-2) ≤ swCd (p*(k-2)) L := by
      apply (mul_le_mul_iff_left₀ hl).mp
      calc
        _ = (p:ℝ)*((k:ℝ)-2) := by rw [← hb]; ring
        _ ≤ _ := H
    exact_mod_cast (show (E:ℝ) < (swCd (p*(k-2)) L : ℝ)+1 by nlinarith [mul_nonneg (sub_nonneg.mpr heq) (sub_nonneg.mpr hts')])
