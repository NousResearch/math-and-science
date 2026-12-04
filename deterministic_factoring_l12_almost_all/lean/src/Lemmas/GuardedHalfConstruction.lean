import Lemmas.GuardedDoubling
namespace V7
open WeierstrassCurve.Affine
/-- Explicit rational half for a square abscissa on the irreducibly marked curve. -/
theorem guardedHalfConstruction {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b x y : F} (h2 : (2:F) ≠ 0) (hb : b ≠ 0) (hD : ¬ IsSquare (a^2-4*b)) (hx : x ≠ 0) (hs : IsSquare x)
    (H : (markedWE a b).Nonsingular x y) : Even (Point.some x y H) := by
  obtain ⟨t,ht⟩ := hs
  have ht0 : t ≠ 0 := by intro e; exact hx (by simp [ht,e])
  let k := y/t
  have hk : k*t=y := div_mul_cancel₀ _ ht0
  have eqn := (equation_iff x y).mp H.1
  simp at eqn
  have hk2 : k^2 = x^2+a*x+b := by
    apply mul_right_cancel₀ hx
    calc k^2*x = (k*t)^2 := by rw [ht]; ring
         _ = x^2*x+a*x*x+b*x := by rw [hk]; linear_combination eqn
         _ = _ := by ring
  have hprod : (a+2*x-2*k)*(a+2*x+2*k) = a^2-4*b := by linear_combination -4*hk2
  have hn := quadraticChar_neg_one_iff_not_isSquare.mpr hD
  rw [← hprod,map_mul] at hn
  have hchoice : IsSquare (a+2*x-2*k) ∨ IsSquare (a+2*x+2*k) := by
    by_contra! no
    rw [quadraticChar_neg_one_iff_not_isSquare.mpr no.1, quadraticChar_neg_one_iff_not_isSquare.mpr no.2] at hn
    norm_num at hn
  have hchoose : ∃ t k d : F, t ≠ 0 ∧ x=t^2 ∧ k*t=y ∧ k^2=x^2+a*x+b ∧ d^2=a+2*x-2*k ∧ d ≠ 0 := by
    rcases hchoice with ⟨d,hd⟩ | ⟨d,hd⟩
    · refine ⟨t,k,d,ht0,by rw [ht]; ring,hk,hk2,by linear_combination -hd,?_⟩
      intro e; apply hD; rw [←hprod,hd,e]; simp
    · refine ⟨-t,-k,d,neg_ne_zero.mpr ht0,by rw [ht];ring,by simpa using hk,by simpa using hk2,by linear_combination -hd,?_⟩
      intro e; apply hD; rw [←hprod,hd,e]; simp
  obtain ⟨t,k,d,_,ht,hk,hk2,hd,hd0⟩ := hchoose
  let X := x-k-t*d
  let Y := d*X
  let l := d-t
  have ha : a = d^2-2*x+2*k := by linear_combination -hd
  have hb' : b = k^2-x^2-a*x := by linear_combination -hk2
  have hbX : b=X*(X+2*t*d) := by dsimp [X]; rw [hb',ha,ht]; ring
  have hX : X ≠ 0 := by intro e; exact hb (by rw [hbX,e,zero_mul])
  have hY := mul_ne_zero hd0 hX
  have hslope : 3*X^2+2*a*X+b = l*(Y+Y) := by dsimp [Y,l,X]; rw [hb',ha,ht]; ring
  have heq : Y^2=X^3+a*X^2+b*X := by dsimp [Y,X]; rw [hb',ha,ht]; ring
  have hneg : Y ≠ (markedWE a b).negY X Y := by simp only [negY,zero_mul,sub_zero]; intro e; exact mul_ne_zero h2 hY (by linear_combination e)
  have hns : (markedWE a b).Nonsingular X Y := (nonsingular_iff X Y).2 ⟨(equation_iff X Y).2 (by simpa using heq),Or.inr hneg⟩
  have hden : Y + Y ≠ 0 := by intro e; apply hneg; simp only [negY,zero_mul,sub_zero]; linear_combination e
  have hsl : (markedWE a b).slope X X Y Y = l := by
    rw [slope_of_Y_ne rfl hneg]; simp only [zero_mul,sub_zero,negY,sub_neg_eq_add]; exact (div_eq_iff hden).2 hslope
  have hdx : (markedWE a b).addX X X l = x := by simp only [addX,zero_mul,add_zero]; dsimp [l,X];rw [ha,ht];ring
  refine ⟨Point.some X Y hns,?_⟩
  rw [Point.add_of_Y_ne hneg,Point.some.injEq,hsl]
  refine ⟨hdx.symm,?_⟩
  simp only [addY,negY,zero_mul,sub_zero,negAddY,hdx]
  dsimp [l,Y,X]; rw [←hk,ht]; ring
end V7
