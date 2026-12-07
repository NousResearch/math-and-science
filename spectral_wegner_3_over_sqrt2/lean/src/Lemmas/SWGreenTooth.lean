import Lemmas.SWBase
private theorem gamp (m : ℕ) : (swAmp (m+1):ℝ) = 2*(swAmp m : ℝ)+2 := by
  have p := Nat.two_pow_pos m
  have e : swAmp (m+1) = 2*swAmp m + 2 := by
    simp only [swAmp, pow_succ]
    omega
  exact_mod_cast e
theorem swGreenTooth (m : ℕ) (x y : ℝ) (hx : m=0 → x=0) : ∃ f : ℕ → ℝ, f 0=y ∧ 3/Real.sqrt 2 * (∑ t ∈ Finset.range m, f (t+1)^2) - 2*(∑ t ∈ Finset.range m, f t * f (t+1)) = (1/Real.sqrt 2)*((1+1/(swAmp m : ℝ))*x^2-2*y*x) := by
  induction m generalizing x y with
  | zero => exact ⟨fun _ => y, rfl, by simp [hx rfl]⟩
  | succ m ih =>
    let A : ℝ := swAmp m
    let q : ℝ := 1/Real.sqrt 2
    have hq : 2*q*q = 1 := by dsimp [q]; field_simp; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    let v := q*x
    let w := A/(A+1)*v
    have hw : m=0 → w=0 := by rintro rfl; norm_num [w,A,swAmp]
    obtain ⟨g,hg,he⟩ := ih w v hw
    let f : ℕ → ℝ | 0 => y | t+1 => g t
    refine ⟨f,rfl,?_⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    change 3/Real.sqrt 2 * ((∑ t ∈ Finset.range m, g (t+1)^2) + g 0 ^2) - 2*((∑ t ∈ Finset.range m, g t * g (t+1)) + y*g 0) = _
    rw [hg, mul_add, mul_add]
    rw [show ∀ a b c d : ℝ, a+b-(c+d) = a-c+b-d by intros; ring,he]
    change q*((1+1/A)*w^2-2*v*w) + (3/Real.sqrt 2)*v^2 - 2*(y*v) = _
    rw [gamp]
    have ha : 0 ≤ A := Nat.cast_nonneg _
    change q*((1+1/A)*w^2-2*v*w) + (3/Real.sqrt 2)*v^2 - 2*(y*v) = q*((1+1/(2*A+2))*x^2-2*y*x)
    rw [show 3/Real.sqrt 2 = 3*q by dsimp [q]; ring]
    dsimp only [v,w]
    by_cases hz : A = 0
    · rw [hz]; norm_num; linear_combination (3*q*x^2/2)*hq
    · field_simp [hz,show A+1 ≠ 0 by linarith,show 2*A+2 ≠ 0 by linarith]
      grobner
