import Lemmas.LambertCoordinate
open Polynomial
namespace V7
theorem cmModel {p : ℕ} [Fact p.Prime] (hp : 3<p) (j t : ZMod p) (hj : j≠0) (hje : j≠1728) (ht : t≠0) (F : Polynomial (Polynomial R6)) (f : R6 →+* ZMod p) (hv : F.eval₂ (eval₂RingHom f j) (t^2*(j*(j-1728))) = 0) (hpoly : ∀ a b : ZMod p, disc a b ≠ 0 → ∀ v : ZMod p, F.eval₂ (eval₂RingHom f (jInv a b)) v = v^(p+1)-v*w a b^p*g a b*hasse p a b^2) : ∃ a b : ZMod p, disc a b ≠ 0 ∧ jInv a b = j ∧ hasse p a b ^ 2 = t^2 := by
  have h2 : (2:ZMod p) ≠ 0 := by intro h; have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h; exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hd
  have h3 : (3:ZMod p) ≠ 0 := by intro h; have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h; exact (Nat.not_dvd_of_pos_of_lt (by decide) hp) hd
  have hc : (1728:ZMod p)≠0 := by convert mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3) using 1; norm_num
  let c := j/(1728-j)
  have he : (1728:ZMod p)-j≠0 := sub_ne_zero.mpr hje.symm
  have hd : disc (3*c) (2*c) = -(1728:ZMod p)^2*j^2/(1728-j)^3 := by dsimp [disc,c]; field_simp [he]; ring
  have hdisc : disc (3*c) (2*c) ≠ 0 := by rw [hd]; exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hc)) (pow_ne_zero 2 hj)) (pow_ne_zero 3 he)
  have hjv : jInv (3*c) (2*c) = j := by unfold jInv; rw [hd]; dsimp [c]; field_simp [he,hc,hj]; ring
  refine ⟨3*c,2*c,hdisc,hjv,?_⟩
  let W := j*(j-1728)
  let v := t^2*W
  have hW : W≠0 := mul_ne_zero hj (sub_ne_zero.mpr hje)
  have hv0 : v≠0 := mul_ne_zero (pow_ne_zero 2 ht) hW
  have H := hpoly (3*c) (2*c) hdisc v
  rw [hjv,hv,pow_succ,ZMod.pow_card,ZMod.pow_card] at H
  have hw := weightIdentity (3*c) (2*c) hdisc
  rw [hjv] at hw
  have heq : v*v = v*(W*hasse p (3*c) (2*c)^2) := by calc
    _ = v*w (3*c) (2*c)*g (3*c) (2*c)*hasse p (3*c) (2*c)^2 := (sub_eq_zero.mp H.symm)
    _ = _ := by rw [←show w (3*c) (2*c)*g (3*c) (2*c) = W from hw]; ring
  have h := mul_left_cancel₀ hv0 heq
  exact (mul_right_cancel₀ hW (h.trans (mul_comm W _))).symm
end V7
