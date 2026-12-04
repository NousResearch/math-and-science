import Lemmas.OrbitModel
namespace F4InstantonComplex

theorem triality_factors (s t : ℝ) (q d : ℝ) (hq : q = s^2+3*t^2) (hd : d = (s+t)*(-s+t)*(-2*t)) : (q ≠ 0 → scalarTriality q d 0 ≠ 0) ∧ ∀ μ ∈ diagCandidates s t, scalarTriality q d μ = 0 ∧ 3/8*q ≤ μ ∧ μ ≤ 7/8*q := by
  let a (l : ℝ) := 3/4*q - 9/32*l^2
  let b (l : ℝ) := 7/12*q + 7/32*l^2
  have fa (x : ℝ) : (x-3/4*q)*(x-15/32*q)^2+(9/32)^3*d^2 = (x-a (s+t))*(x-a (-s+t))*(x-a (-2*t)) := by
    dsimp [a]; rw [hq, hd]; ring
  have fb (x : ℝ) : (x-7/12*q)*(x-77/96*q)^2-(7/32)^3*d^2 = (x-b (s+t))*(x-b (-s+t))*(x-b (-2*t)) := by
    dsimp [b]; rw [hq, hd]; ring
  have roots (x : ℝ) : scalarTriality q d x = 0 ↔ x ∈ diagCandidates s t := by
    rw [scalarTriality, fa, fb]
    simp only [mul_eq_zero, sub_eq_zero, diagCandidates, Set.mem_ofPred_eq, ← hq, or_and_right, exists_or, exists_eq_left]
    dsimp only [a, b]
    tauto
  have hnon : 0 ≤ q := by rw [hq]; positivity
  have bounds (x : ℝ) (hx : x ∈ diagCandidates s t) : 3/8*q ≤ x ∧ x ≤ 7/8*q := by
    simp only [diagCandidates, Set.mem_ofPred_eq, ← hq] at hx
    rcases hx with rfl | rfl | ⟨l, hl, hxl⟩
    · constructor <;> linarith
    · constructor <;> linarith
    · have hls : 3*l^2 ≤ 4*q := by
        rw [hq]; rcases hl with rfl | rfl | rfl <;> nlinarith [sq_nonneg (s-3*t), sq_nonneg (s+3*t), sq_nonneg s]
      rcases hxl with rfl | rfl <;> constructor <;> nlinarith [sq_nonneg l]
  constructor
  · intro hn hzero
    have hb := (bounds 0 ((roots 0).mp hzero)).1
    exact hn (by linarith)
  · intro x hx
    exact ⟨(roots x).mpr hx, bounds x hx⟩
end F4InstantonComplex
