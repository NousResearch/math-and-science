import Lemmas.AlbertCore
namespace F4InstantonComplex
noncomputable section
def diagV (s t : ℝ) : V := s • eVec 0 + (Real.sqrt 3*t) • eVec 1
def AlbertAction (g : V ≃ₗᵢ[ℝ] V) : Prop := ∃ a : Albert ≃ Albert, (∀ v, a (toAlbert v) = toAlbert (g v)) ∧ (∀ X Y, a (jmul X Y) = jmul (a X) (a Y)) ∧ (∀ X Y, a (Albert.sub X Y) = Albert.sub (a X) (a Y)) ∧ (∀ X, jtrace (a X) = jtrace X) ∧ (∀ X, jdet (a X) = jdet X)
def scalarTriality (q d x : ℝ) : ℝ := (x-3/8*q)*(x-7/8*q)*((x-3/4*q)*(x-15/32*q)^2+(9/32)^3*d^2)*((x-7/12*q)*(x-77/96*q)^2-(7/32)^3*d^2)
def IsValue (ξ : V) (μ : ℝ) : Prop := ∃ w : Q2, w ≠ 0 ∧ L2 ξ w = μ • w
def fiberFacts (ξ : V) : Prop := ((ξ ≠ 0) → Module.finrank ℝ (LinearMap.range (d1 ξ)) = 25 ∧ Module.finrank ℝ (LinearMap.range (d2 ξ)) = 248 ∧ scalarTriality (‖ξ‖^2) (jdet (toAlbert ξ)) 0 ≠ 0) ∧ (∀ μ, IsValue ξ μ → μ ≠ 0 → scalarTriality (‖ξ‖^2) (jdet (toAlbert ξ)) μ = 0 ∧ 3/8*‖ξ‖^2 ≤ μ ∧ μ ≤ 7/8*‖ξ‖^2)
def diagCandidates (s t : ℝ) : Set ℝ := let q := s^2+3*t^2; {x | x=3/8*q ∨ x=7/8*q ∨ ∃ l : ℝ, (l=s+t ∨ l= -s+t ∨ l= -2*t) ∧ (x=3/4*q-9/32*l^2 ∨ x=7/12*q+7/32*l^2)}
theorem diag_invariants (s t : ℝ) : ‖diagV s t‖^2 = s^2+3*t^2 ∧ jdet (toAlbert (diagV s t)) = (s+t)*(-s+t)*(-2*t) := by
  have coord (i : Fin 26) : diagV s t i = (if i = 0 then s else 0) + (if i = 1 then Real.sqrt 3*t else 0) := by
    by_cases h : i = 0 <;> by_cases k : i = 1 <;> simp [diagV, eVec, h, k, Ne.symm, eq_comm] at *
  have z (i : Fin 26) (hi : 2 ≤ i.val) : diagV s t i = 0 := by
    have h : i ≠ 0 := by intro e; subst i; contradiction
    have k : i ≠ 1 := by intro e; subst i; contradiction
    simp [coord, h, k]
  have c0 : diagV s t 0 = s := by norm_num [coord]
  have c1 : diagV s t 1 = Real.sqrt 3*t := by norm_num [coord]
  have hr : Real.sqrt 3 ≠ 0 := by positivity
  constructor
  · rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Fin.sum_univ_succ]
    have htail (i : Fin 24) : diagV s t i.succ.succ = 0 := z _ (by simp)
    simp [c0, c1, htail, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · have hm : toAlbert (diagV s t) = ⟨s+t, -s+t, -2*t, 0, 0, 0⟩ := by
      unfold toAlbert
      congr 1
      · rw [c0,c1]; field_simp
      · rw [c0,c1]; field_simp
      · rw [c1]; field_simp
      · funext i; exact z _ (by change 2 ≤ 2 + i.val; omega)
      · funext i; exact z _ (by change 2 ≤ 10 + i.val; omega)
      · funext i; exact z _ (by change 2 ≤ 18 + i.val; omega)
    rw [hm]; simp [jdet, odot, omul]
end
end F4InstantonComplex
