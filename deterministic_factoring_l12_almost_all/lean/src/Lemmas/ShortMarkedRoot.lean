import Lemmas.TraceMoment
import Lemmas.LambertCoordinate
namespace V7
open WeierstrassCurve WeierstrassCurve.Affine
private theorem uniqueTwo {G : Type*} [AddCommGroup G] [Finite G] (hc : Nat.card G % 4 = 2) : ∃! x : G, x ≠ 0 ∧ 2 • x = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hd : 2 ∣ Fintype.card G := by rw [← Nat.card_eq_fintype_card]; omega
  obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card 2 hd
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  have hx2 : 2 • x = 0 := hx ▸ addOrderOf_nsmul_eq_zero x
  refine ⟨x, ⟨hx0,hx2⟩, ?_⟩
  rintro y ⟨hy,hy2⟩
  let H := AddSubgroup.zmultiples x
  let f := QuotientAddGroup.mk' H
  have eq := H.card_eq_card_quotient_mul_card_addSubgroup
  rw [show Nat.card H = 2 from (Nat.card_zmultiples x).trans hx] at eq
  have hq2 : 2 • f y = 0 := by rw [←map_nsmul,hy2,map_zero]
  have hq := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard (f y))
  have hh : Nat.card (G ⧸ H) = 2*(Nat.card (G ⧸ H)/2)+1 := by omega
  rw [hh,add_nsmul,one_nsmul,mul_nsmul,hq2,nsmul_zero,zero_add] at hq
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff y).mp hq)
  have h2z : (2:ℤ) • x = 0 := by simpa only [two_zsmul,two_nsmul] using hx2
  rcases Int.even_or_odd k with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [← two_mul, mul_comm, mul_zsmul, h2z, zsmul_zero] at hk; exact (hy hk.symm).elim
  · rw [add_zsmul,one_zsmul,mul_comm,mul_zsmul,h2z,zsmul_zero,zero_add] at hk; exact hk.symm

theorem shortMarkedRoot {p : ℕ} [Fact p.Prime] (hp : 3 < p) (A B : ZMod p) (hd : disc A B ≠ 0) (h : ℕ) (hm : h%4 = 2) (ht : traceZ p A B = (p:ℤ)+1-h) : ∃! r : ZMod p, r^3+A*r+B=0 := by
  classical
  let F := ZMod p
  let W : WeierstrassCurve.Affine F := ⟨0,0,0,A,B⟩
  let f (x : F) := x^3+A*x+B
  have hΔ : W.Δ ≠ 0 := by convert hd using 1; simp [W,Δ,b₂,b₄,b₆,b₈,disc]; ring
  have he (x y : F) : W.Nonsingular x y ↔ y^2 = f x := by rw [←equation_iff_nonsingular_of_Δ_ne_zero hΔ,equation_iff]; simp [W,f]
  let T (x : F) := {y : F // y^2=f x}
  let E : W.Point ≃ Option (Σ x : F, T x) := {
    toFun := fun P => match P with | .zero => none | .some x y H => some ⟨x,⟨y,(he x y).mp H⟩⟩
    invFun := fun P => match P with | none => .zero | some ⟨x,⟨y,H⟩⟩ => .some x y ((he x y).mpr H)
    left_inv := by intro P; cases P <;> rfl
    right_inv := by rintro (_|⟨x,y,h⟩) <;> rfl }
  let _ : Fintype W.Point := Fintype.ofEquiv _ E.symm
  have hF : ringChar F ≠ 2 := by change ringChar (ZMod p) ≠ 2; rw [ZMod.ringChar_zmod_n]; omega
  have hc (x : F) : (Nat.card (T x) : ℤ) = quadraticChar F (f x) + 1 := by
    rw [←quadraticChar_card_sqrts hF (f x),Set.toFinset_card, ←Nat.card_eq_fintype_card]; rfl
  have hcnt : (Nat.card W.Point : ℤ) = h := by
    rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_sigma]
    push_cast
    simp only [←Nat.card_eq_fintype_card,hc,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ, nsmul_eq_mul, mul_one]
    simp [F, f, ZMod.card]; simp [traceZ] at ht; linarith
  have hcn : Nat.card W.Point = h := by exact_mod_cast hcnt
  obtain ⟨P,⟨hn,htwo⟩,uniq⟩ := uniqueTwo (G:=W.Point) (hcn ▸ hm)
  cases P with
  | zero => exact (hn rfl).elim
  | some x y H =>
    have hpneg := add_eq_zero_iff_eq_neg.mp (by simpa only [two_nsmul] using htwo : Point.some x y H + Point.some x y H = 0)
    rw [Point.neg_some,Point.some.injEq] at hpneg
    have hy : y = -y := by simpa [W, negY] using hpneg.2
    have h2 : (2:F) ≠ 0 := by change (2:ZMod p)≠0; intro e; have h' := (ZMod.natCast_eq_zero_iff 2 p).mp e; have := Nat.le_of_dvd (by decide : 0<2) h'; omega
    have hy0 : y = 0 := (mul_eq_zero.mp (show 2*y=0 by linear_combination hy)).resolve_left h2
    subst y
    refine ⟨x, (by simpa [f] using ((he x 0).mp H).symm), ?_⟩
    intro u hu
    have Hu := (he u 0).mpr (by simpa [f] using hu.symm)
    have Hu2 : 2 • Point.some u 0 Hu = 0 := by rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by simp [W, negY])
    exact ((Point.some.injEq ..).mp (uniq _ ⟨Point.some_ne_zero Hu,Hu2⟩)).1
end V7
