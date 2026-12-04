import Mathlib
namespace V7
open PowerSeries
variable {R : Type*} [CommRing R]
private theorem existsInvSqrt (T : PowerSeries R) (hT : constantCoeff T = 1) (h2 : IsUnit (2 : R)) : ∃ k : PowerSeries R, constantCoeff k = 1 ∧ T*k^2=1 := by
  obtain ⟨i, hi⟩ := h2.exists_right_inv
  let v : PowerSeries R := C i
  have hv : 2*v=1 := by simpa only [v, map_mul, map_one, map_ofNat] using congrArg (C : R →+* PowerSeries R) hi
  let w : PowerSeries R := (1-T)*v^2
  have hw : constantCoeff w = 0 := by simp [w,hT]
  let S : PowerSeries R →ₐ[R] PowerSeries R := substAlgHom (HasSubst.of_constantCoeff_zero' hw)
  let M := PowerSeries.map (Nat.castRingHom R)
  let f := S (M catalanSeries)
  have hX : S X = w := substAlgHom_X (HasSubst.of_constantCoeff_zero' hw)
  have hcat : f^2*w+1=f := by
    have H := congrArg (fun t => S (M t)) catalanSeries_sq_mul_X_add_one
    simpa only [M, f, map_add, map_one, map_mul, map_pow, map_X, hX] using H
  let g := 1-2*w*f
  have hg : g^2=T := by
    dsimp [g]
    calc (1-2*w*f)^2 = 1-4*w := by linear_combination 4*w*hcat
         _ = T := by dsimp [w]; linear_combination (T-1)*(2*v+1)*hv
  have hcg : constantCoeff g = 1 := by simp [g, hw]
  let k := invOfUnit g 1
  have hk : g*k=1 := mul_invOfUnit g 1 (by simpa using hcg)
  refine ⟨k, by simp [k, constantCoeff_invOfUnit], ?_⟩
  rw [← hg, ← mul_pow, hk, one_pow]
theorem tateCoordinateOfCubic (A B : R) (T : PowerSeries R) (hT : constantCoeff T = 1) (h2 : IsUnit (2 : R)) (hEq : ((1+X)*(X*derivative T-2*T))^2 = 4*(T^3+C A*X^4*T+C B*X^6)) : ∃ k : PowerSeries R, constantCoeff k = 1 ∧ ((1+X)*derivative (X*k))^2=1+C A*(X*k)^4+C B*(X*k)^6 := by
  obtain ⟨k,hk,h⟩ := existsInvSqrt T hT h2
  refine ⟨k,hk,?_⟩
  have hh := congrArg derivative h
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, pow_one, Nat.cast_ofNat, Derivation.map_one_eq_zero] at hh
  have hd : derivative T*k^3 + 2*derivative k=0 := by linear_combination k*hh - (2*derivative k)*h
  have he : (X*derivative T-2*T)*k^3 = -2*derivative (X*k) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X]
    linear_combination X*hd - 2*k*h
  have h4 : IsUnit (4 : PowerSeries R) := by
    have ht : IsUnit (2 : PowerSeries R) := by simpa only [map_ofNat] using h2.map (C : R →+* PowerSeries R)
    convert ht.mul ht using 1; norm_num
  apply h4.mul_left_cancel
  calc 4*((1+X)*derivative (X*k))^2 = ((1+X)*(X*derivative T-2*T))^2 * k^6 := by linear_combination - ((1+X)^2)*((X*derivative T-2*T)*k^3 - 2*derivative (X*k))*he
       _ = 4*(1+C A*(X*k)^4+C B*(X*k)^6) := by
         rw [hEq]
         linear_combination 4*(T^2*k^4+T*k^2+1+C A*X^4*k^4)*h
end V7
