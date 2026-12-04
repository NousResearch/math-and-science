import Lemmas.SearchSource
open Real
namespace V7
private theorem sizeLogBound (n : ℕ) (hn : 0 < n) : (n.size : ℝ) ≤ 1 + 2 * log n := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.size_pos.mpr hn))
  have hpow : 2^k ≤ n := Nat.lt_size.mp (by omega)
  have hreal : (2:ℝ)^k ≤ (n:ℝ) := by exact_mod_cast hpow
  have hlog := log_le_log (by positivity) hreal
  rw [log_pow] at hlog
  rw [hk, Nat.cast_succ]
  have htwo : 0 ≤ 2 * log 2 - 1 := by linarith [log_two_gt_d9]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) htwo]
private theorem logPair (N : ℕ) (hN : 4 ≤ N) : (N.size : ℝ) ≤ 4 * log N ∧ (N.size.size : ℝ) ≤ 36 * log (log N) ∧ 0 ≤ log (log N) := by
  have hL : 4 / 3 ≤ log (N:ℝ) := by
    have hl := log_le_log (by norm_num : (0:ℝ) < 2 ^ 2) (show (2:ℝ)^2 ≤ N by norm_num; exact_mod_cast hN)
    rw [log_pow] at hl
    norm_num at hl
    linarith [log_two_gt_d9]
  have hl : 1 / 4 ≤ log (log (N:ℝ)) := by
    have h := log_le_log (by norm_num : (0:ℝ) < 4/3) hL
    have h' := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<4/3)
    norm_num at h'
    linarith
  have hs : (N.size : ℝ) ≤ 4 * log N := by linarith [sizeLogBound N (by omega)]
  have hp : 0 < N.size := Nat.size_pos.mpr (by omega)
  have hlog := log_le_log (Nat.cast_pos.mpr hp) hs
  rw [log_mul (by norm_num) (by linarith : log (N:ℝ) ≠ 0)] at hlog
  exact ⟨hs, by linarith [sizeLogBound N.size hp, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)], by linarith⟩
private theorem sqrtPair {n m : ℕ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hn : (n:ℝ) ≤ 4*x) (hm : (m:ℝ) ≤ 36*y) : ((n*m).sqrt:ℝ) ≤ 12*(√x*√y) := by
  have h : ((n*m).sqrt : ℝ) * ((n*m).sqrt : ℝ) ≤ (n:ℝ)*m := by exact_mod_cast Nat.sqrt_le (n*m)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    _ ≤ (n:ℝ)*m := by simpa [pow_two] using h
    _ ≤ (4*x)*(36*y) := mul_le_mul hn hm (by positivity) (by positivity)
    _ = (12*(√x*√y))^2 := by rw [mul_pow, mul_pow, sq_sqrt hx, sq_sqrt hy]; ring
private theorem runtimePower (D K b n : ℕ) :
  K*(n+1)^b*(2^(D*(n*n.size).sqrt))^3 + 1 ≤ (K+1)*2^((b+3*D)*(n*n.size).sqrt) := by
  let s := (n*n.size).sqrt
  have hsize : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  have hm : n.size ≤ s := Nat.le_sqrt.mpr (Nat.mul_le_mul_right n.size hsize)
  have hbase : n+1 ≤ 2^s := (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) hm)
  have hprod : (n+1)^b*(2^(D*s))^3 ≤ 2^((b+3*D)*s) := calc
    _ ≤ (2^s)^b*(2^(D*s))^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase b)
    _ = _ := by rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]; congr 1 <;> ring
  rw [mul_assoc, Nat.add_mul, one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left K hprod) (Nat.pow_pos (by decide))

theorem absorbRuntime (D K b : ℕ) : ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ ∀ C ≥ C₀, ∀ N : ℕ, 4 ≤ N → K*(N.size+1)^b*(V7.cutoff D N)^3 < Nat.floor (C * V7.scale N c) := by
  let q := b+3*D
  let c := ((q:ℝ)+1)*12
  refine ⟨c, (K:ℝ)+1, by dsimp [c]; positivity, by positivity, ?_⟩
  intro C hC N hN
  let s := (N.size*N.size.size).sqrt
  obtain ⟨hn, hm, hy⟩ := logPair N hN
  have hs : (s:ℝ) ≤ 12*(√(log N)*√(log (log N))) := sqrtPair (log_natCast_nonneg N) hy hn hm
  have hpow : (2:ℝ)^(q*s) ≤ V7.scale N c := by
    have he : (1 - 1/2 : ℝ) = 1/2 := by norm_num
    rw [V7.scale, he, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
    calc
      (2:ℝ)^(q*s) = exp (↑(q*s) * log 2) := by rw [exp_nat_mul, exp_log (by norm_num)]
      _ ≤ _ := by
        apply exp_le_exp.mpr
        rw [Nat.cast_mul]
        calc
          (q:ℝ)*s*log 2 ≤ (q:ℝ)*s*1 := mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (by positivity)
          _ ≤ (q:ℝ)*(12*(√(log N)*√(log (log N)))) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hs (by positivity)
          _ ≤ c*√(log N)*√(log (log N)) := by dsimp [c]; nlinarith [mul_nonneg (sqrt_nonneg (log N)) (sqrt_nonneg (log (log N)))]
  apply Nat.lt_of_succ_le
  apply Nat.le_floor
  have hh : ((K*(N.size+1)^b*(V7.cutoff D N)^3+1 : ℕ):ℝ) ≤ (((K+1)*2^(q*s) : ℕ):ℝ) := by exact_mod_cast runtimePower D K b N.size
  refine hh.trans ?_
  push_cast
  exact mul_le_mul hC hpow (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) K])
end V7
