import Lemmas.SmoothWindows
namespace V7
private theorem blockBound {X P : ℕ} (hP : 0 < P) (h : ((badPrimes P).card : ℝ) ≤ (P:ℝ)^(2/3:ℝ)) :
  (((badPrimes P).biUnion (fun p => (Finset.Ioc 0 X).filter (p ∣ ·))).card : ℝ) ≤ X*(P:ℝ)^(-(1/3):ℝ) := by
  classical
  have hpos : (0:ℝ)<P := by exact_mod_cast hP
  calc
    _ ≤ ∑ p ∈ badPrimes P, ((X / p : ℕ) : ℝ) := by exact_mod_cast (Finset.card_biUnion_le.trans_eq (Finset.sum_congr rfl fun p _ => Nat.Ioc_filter_dvd_card_eq_div X p))
    _ ≤ ∑ _p ∈ badPrimes P, (X:ℝ)/P := by
      apply Finset.sum_le_sum; intro p hp
      have hp' := (Finset.mem_Icc.mp (Finset.mem_filter.mp (show p ∈ (Finset.Icc P (2*P)).filter _ from hp)).1).1
      exact Nat.cast_div_le.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos (by exact_mod_cast hp'))
    _ = ((badPrimes P).card:ℝ)*((X:ℝ)/P) := by simp
    _ ≤ (P:ℝ)^(2/3:ℝ)*((X:ℝ)/P) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [show -(1/3:ℝ) = 2/3-1 by norm_num,Real.rpow_sub_one hpos.ne']; ring
/-- Dyadic bad-prime counts imply the complete bad-divisor bound, with no bound on multiplicity. -/
theorem badDivisorCount (X U : ℕ) (hU : 0<U) (hbad : ∀ P ≥ U, ((badPrimes P).card : ℝ) ≤ (P:ℝ)^(2/3:ℝ)) (S : Finset ℕ) (hS : ∀ n ∈ S, 0<n ∧ n≤X ∧ ∃ p, U≤p ∧ p.Prime ∧ ¬ good p ∧ p∣n) :
    (S.card:ℝ) ≤ (X:ℝ)*(U:ℝ)^(-(1/3):ℝ)*(1-(2:ℝ)^(-(1/3):ℝ))⁻¹ := by
  classical
  let P (i : ℕ) := 2^i*U
  let B (i : ℕ) := (badPrimes (P i)).biUnion fun p => (Finset.Ioc 0 X).filter (p∣·)
  have sub : S ⊆ (Finset.range (X+1)).biUnion B := by
    intro n hn
    obtain ⟨hnp,hnx,p,hpu,hp,hg,hd⟩ := hS n hn
    let i := (p/U).log2
    have hpos : p/U ≠ 0 := (Nat.div_pos hpu hU).ne'
    have hpX := (Nat.le_of_dvd hnp hd).trans hnx
    have hlow : P i ≤ p := (Nat.le_div_iff_mul_le hU).mp (Nat.log2_self_le hpos)
    have hhi : p < 2*(P i) := by
      have hi := (Nat.log2_lt hpos).mp (Nat.lt_succ_self i)
      rw [Nat.div_lt_iff_lt_mul hU,pow_succ] at hi
      simpa [P,mul_assoc,mul_comm,mul_left_comm] using hi
    apply Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by have := (Nat.log2_le_self (p/U)).trans ((Nat.div_le_self p U).trans hpX); omega),?_⟩
    exact Finset.mem_biUnion.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlow,hhi.le⟩,hp,hg⟩, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hnp,hnx⟩,hd⟩⟩
  let r := (2:ℝ)^(-(1/3):ℝ)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have bp (i : ℕ) : (B i).card ≤ (B i).card := le_rfl
  have hb (i : ℕ) : ((B i).card:ℝ) ≤ ((X:ℝ)*(U:ℝ)^(-(1/3):ℝ))*r^i := by
    have hUP : U ≤ P i := Nat.le_mul_of_pos_left U (by positivity)
    apply (blockBound (hU.trans_le hUP) (hbad _ hUP)).trans_eq
    simp only [P,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul (by norm_num),mul_comm (i:ℝ),Real.rpow_mul_natCast (by norm_num)]
    dsimp [r];ring
  calc
    (S.card:ℝ) ≤ (((Finset.range (X+1)).biUnion B).card:ℝ) := by exact_mod_cast Finset.card_le_card sub
    _ ≤ ∑ i ∈ Finset.range (X+1), ((B i).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range (X+1), ((X:ℝ)*(U:ℝ)^(-(1/3):ℝ))*r^i := Finset.sum_le_sum fun i _ => hb i
    _ ≤ _ := by rw [← Finset.mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity); exact ((summable_geometric_of_lt_one hr hr1).sum_le_tsum _ (fun n _ => pow_nonneg hr n)).trans_eq (tsum_geometric_of_lt_one hr hr1)
end V7
