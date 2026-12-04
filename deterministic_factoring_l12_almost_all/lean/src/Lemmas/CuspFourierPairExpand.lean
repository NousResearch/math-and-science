import Lemmas.CuspRotatedSeries
namespace V7
noncomputable section

theorem cuspFourierPairMk (c : ℕ → R6) {q a : ℂ} (h : HasSum (fun n => rc (c n) * q^n) a) : (PowerSeries.mk c,a) ∈ cuspEvaluationPairs q := by
  change HasSum (fun n => (PowerSeries.map rc (PowerSeries.mk c)).coeff n * q^n) a
  simpa only [PowerSeries.coeff_map,PowerSeries.coeff_mk] using h

theorem cuspFourierPairX (q : ℂ) : (PowerSeries.X,q) ∈ cuspEvaluationPairs q := by
  change HasSum (fun n => (PowerSeries.map rc PowerSeries.X).coeff n * q^n) q
  rw [PowerSeries.map_X]; apply (hasSum_ite_eq (1:ℕ) q).congr_fun
  intro n; rw [PowerSeries.coeff_X]; split_ifs with hn <;> simp_all

theorem cuspFourierPairPow {A : PowerSeries R6} {q a : ℂ} (h : (A,a) ∈ cuspEvaluationPairs q) (n : ℕ) : (A^n,a^n) ∈ cuspEvaluationPairs q := (cuspEvaluationPairs q).pow_mem (x := (A,a)) h n

theorem cuspFourierPairMul {A B : PowerSeries R6} {q a b : ℂ} (ha : (A,a) ∈ cuspEvaluationPairs q) (hb : (B,b) ∈ cuspEvaluationPairs q) : (A*B,a*b) ∈ cuspEvaluationPairs q := (cuspEvaluationPairs q).mul_mem (x := (A,a)) (y := (B,b)) ha hb

theorem cuspFourierPairSub {A B : PowerSeries R6} {q a b : ℂ} (ha : (A,a) ∈ cuspEvaluationPairs q) (hb : (B,b) ∈ cuspEvaluationPairs q) : (A-B,a-b) ∈ cuspEvaluationPairs q := (cuspEvaluationPairs q).sub_mem (x := (A,a)) (y := (B,b)) ha hb

theorem cuspFourierPairExpand {p : ℕ} (hp : p ≠ 0) {A : PowerSeries R6} {q a : ℂ} (h : (A,a) ∈ cuspEvaluationPairs (q^p)) : (PowerSeries.expand p hp A,a) ∈ cuspEvaluationPairs q := by
  change HasSum (fun n => (PowerSeries.map rc (PowerSeries.expand p hp A)).coeff n * q^n) a
  rw [PowerSeries.map_expand]; exact cuspExpandHasSum p hp q a h
end
end V7
