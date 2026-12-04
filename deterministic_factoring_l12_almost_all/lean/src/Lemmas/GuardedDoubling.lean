import Lemmas.ChartHit
namespace V7
abbrev markedWE {F : Type*} [Field F] (a b : F) : WeierstrassCurve.Affine F := ⟨0,a,0,b,0⟩
open WeierstrassCurve.Affine
/-- The abscissa of an affine double is a square, with no restriction on rational two-torsion. -/
theorem guardedDoubleSquare {F : Type*} [Field F] [DecidableEq F] (a b x y : F)
    (P : (markedWE a b).Point) (h : (markedWE a b).Nonsingular x y)
    (e : P+P = Point.some x y h) : IsSquare x := by
  cases P with
  | zero =>
    change (0 : (markedWE a b).Point)+0 = _ at e
    rw [zero_add] at e; exact (Point.some_ne_zero h e.symm).elim
  | some X Y H =>
    let W := markedWE a b
    by_cases hn : Y = W.negY X Y
    · rw [Point.add_of_Y_eq rfl hn] at e
      exact (Point.some_ne_zero h e.symm).elim
    · rw [Point.add_of_Y_ne hn] at e
      have hx := (Point.some.injEq ..).mp e |>.1
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hn] at hx
      have he := (equation_iff X Y).mp H.1
      simp [W, negY] at hn
      simp at he
      simp [W, addX, negY] at hx
      have hden : Y + Y ≠ 0 := by intro hh; apply hn; linear_combination hh
      refine ⟨(X^2-b)/(Y+Y),?_⟩
      rw [← hx, ← sq, div_pow, div_pow]
      generalize hD : (Y+Y)^2 = D
      have hD0 : D ≠ 0 := hD ▸ pow_ne_zero 2 hden
      field_simp [hD0]
      rw [←hD]
      linear_combination -(4*a+8*X) * he
/-- An odd scalar does not change divisibility by two in an abelian group. -/
theorem guardedOddEven {G : Type*} [AddCommGroup G] {P : G} {r : ℕ} (hr : Odd r) : Even (r • P) ↔ Even P := by
  refine ⟨?_,Even.nsmul_right r⟩
  obtain ⟨k,rfl⟩ := hr
  intro h
  have he : Even ((2*k) • P) := (even_two.mul_right k).nsmul_left P
  convert h.sub he using 1
  rw [add_nsmul,one_nsmul,add_sub_cancel_left]
/-- Points with identical abscissa are equal up to negation. A nondouble cannot share an abscissa with a double. -/
theorem guardedXSeparation {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F} {x₁ y₁ x₂ y₂ : F}
    {h₁ : W.Nonsingular x₁ y₁} {h₂ : W.Nonsingular x₂ y₂}
    (hQ : ¬Even (Point.some x₁ y₁ h₁)) (hP : Even (Point.some x₂ y₂ h₂)) : x₁ ≠ x₂ := by
  rintro rfl
  obtain e | e := Y_eq_of_X_eq h₁.1 h₂.1 rfl
  · subst y₂; exact hQ hP
  · have eq : Point.some x₁ y₁ h₁ = -(Point.some x₁ y₂ h₂) := by rw [Point.neg_some,Point.some.injEq]; exact ⟨rfl,e⟩
    exact hQ (eq ▸ hP.neg)
end V7
