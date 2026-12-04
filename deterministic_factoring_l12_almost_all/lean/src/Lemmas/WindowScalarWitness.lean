import Lemmas.WinScalarMargins
import Lemmas.WinScalarAtoms
import Lemmas.WinScalarErr
import Lemmas.WinScalarZones
open Real Filter Topology
namespace V7
theorem windowScalarWitness (K : ℝ) (hK : 0 < K) : ∃ P₀ : ℕ, ∀ P ≥ P₀, ∃ (n:ℕ) (Y R T a : ℝ), winScalarPacket K P n Y R T a := by
  have hL : Tendsto winL atTop atTop := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ)<2))
  apply Eventually.exists_forall_of_atTop
  filter_upwards [hL.eventually (winScalarMargins K),hL.eventually winFactBudget,eventually_ge_atTop (1:ℕ)] with P hm hf hP
  let l := winL P
  let k := winN l
  let y := l/(k:ℝ)
  obtain ⟨hk,hy,hKl,hll,hks,hys,hsl⟩ := hm
  change 0<k at hk
  change 1000000≤y at hy
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hP' : (0:ℝ)<P := by exact_mod_cast hP
  have hky : (k:ℝ)*y = l := by dsimp [y];field_simp
  have hPL : log P = l+log 2 := by dsimp [l,winL]; rw [log_div hP'.ne' (by norm_num)]; ring
  let a := exp (-10*(k:ℝ)-10)
  have Herr := winScErr hK hP (l:=l) rfl hk hky hy hKl hll
  have Hz := winScalarZones Herr.1 Herr.2 hP (l:=l) rfl hk hky hy hks
  refine ⟨k-1,exp y,exp (y/4),(P:ℝ)^2,a,?_⟩
  unfold winScalarPacket
  rw [Nat.sub_add_cancel hk]
  refine ⟨exp_le_exp.mpr (by linarith),?_,exp_pos _,?_,exp_pos _,?_,Hz.2⟩
  · rw [←exp_nat_mul,hky]; exact exp_log (div_pos hP' (by norm_num))
  · apply (log_le_log_iff (exp_pos _) (sq_pos_of_pos hP')).mp
    rw [log_exp,log_pow,hPL]; norm_num
    change y ≤ winS l at hys; change winS l ≤ l/100 at hsl
    linarith [log_two_gt_d9]
  · intro p hp h2
    obtain ⟨H1,H2,H3⟩ := winScalarAtoms (k:=k) hP hp (l:=l) rfl (s:=winS l) rfl hy hys hsl hks hf
    refine ⟨H1,H2,?_⟩
    have hb : 4*a ≤ (1/8:ℝ)^k/2 := by
      apply (log_le_log_iff (by dsimp [a]; positivity) (by positivity)).mp
      dsimp [a]; simp (disch := norm_num) only [log_div,log_mul,log_pow,log_one,log_exp]
      have H := mul_le_mul_of_nonneg_left (log_le_self (by norm_num : 0≤(8:ℝ))) hk'.le
      linarith [log_le_self (by norm_num : 0≤(4:ℝ)),log_two_lt_d9]
    linarith only [H3,Hz.1,hb]
end V7
