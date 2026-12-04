import Lemmas.GuardedDoubling
namespace V7
open WeierstrassCurve WeierstrassCurve.Affine
 theorem guardedMarkedOrder {p : ℕ} [Fact p.Prime] (ho : 2<p) (a b : ZMod p) (hb : b ≠ 0) (hd : a^2-4*b ≠ 0) :
  (Nat.card (markedWE a b).Point : ℤ) = markedOrder p a b := by
  classical
  let F := ZMod p
  let W := markedWE a b
  have h2 : (2 : ZMod p) ≠ 0 := by intro e; have h := (ZMod.natCast_eq_zero_iff 2 p).mp e; have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hΔ : W.Δ ≠ 0 := by
    have e : W.Δ=2^4*b^2*(a^2-4*b) := by simp [W,Δ,b₂,b₄,b₆,b₈];ring
    rw [e]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hb)) hd
  let f (x : F) := x*(x^2+a*x+b)
  have he (x y : F) : W.Nonsingular x y ↔ y^2 = f x := by
    rw [←equation_iff_nonsingular_of_Δ_ne_zero hΔ,equation_iff]
    change (y^2+0*x*y+0*y = x^3+a*x^2+b*x+0) ↔ y^2 = x*(x^2+a*x+b)
    have e : (x^3+a*x^2+b*x+0 : ZMod p)=x*(x^2+a*x+b) := by ring
    simp only [e,zero_mul,add_zero]
  let T (x : F) := {y : F // y^2=f x}
  let E : W.Point ≃ Option (Σ x : F, T x) := {
    toFun := fun P => match P with | .zero => none | .some x y H => some ⟨x,⟨y,(he x y).mp H⟩⟩
    invFun := fun P => match P with | none => .zero | some ⟨x,⟨y,H⟩⟩ => .some x y ((he x y).mpr H)
    left_inv := by intro P; cases P <;> rfl
    right_inv := by rintro (_|⟨x,y,h⟩) <;> rfl }
  have hF : ringChar F ≠ 2 := by change ringChar (ZMod p) ≠ 2; rw [ZMod.ringChar_zmod_n]; omega
  have hc (x : F) : (Nat.card (T x) : ℤ) = quadraticChar F (f x) + 1 := by
    rw [←quadraticChar_card_sqrts hF (f x),Set.toFinset_card, ←Nat.card_eq_fintype_card]
    rfl
  change (Nat.card W.Point : ℤ) = _
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
  push_cast
  simp only [←Nat.card_eq_fintype_card,hc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ, nsmul_eq_mul, mul_one]
  simp [markedOrder,F,f,ZMod.card];ring
end V7
