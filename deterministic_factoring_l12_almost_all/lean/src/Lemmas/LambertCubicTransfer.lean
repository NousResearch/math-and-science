import Mathlib
open PowerSeries
namespace V7.Lambert
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]
def aa (u : R) : PowerSeries R := mk fun n => if n=0 then -3*u^2 else -5*(↑(∑ d ∈ n.divisors, d^3 : ℕ) : R)
def bb (u : R) : PowerSeries R := mk fun n => if n=0 then 2*u^3 else -7*(↑(∑ d ∈ n.divisors, d^5 : ℕ) : R)*u
def slice (u : R) (n : ℕ) : PowerSeries R := if n=0 then 1+X+C u*X^2 else X^2*∑ d ∈ n.divisors, C (d : R)*((1+X)^d + ((1+X : PowerSeries R).invOfUnit 1)^d-2)
def tt (u : R) : PowerSeries (PowerSeries R) := mk fun m => mk fun n => coeff m (slice u n)
def disc (u : R) : PowerSeries (PowerSeries R) := ((1+X)*(X*derivative (tt u)-2*tt u))^2 - 4*((tt u)^3+C (aa u)*X^4*(tt u)+C (bb u)*X^6)
private theorem mapD (f : R →+* S) (a : PowerSeries R) : map f (derivative a) = derivative (map f a) := by
  ext n; simp [coeff_map, coeff_derivative]
private theorem mapInv (f : R →+* S) : map f ((1+X : PowerSeries R).invOfUnit 1) = ((1+X : PowerSeries S).invOfUnit 1) := by
  apply left_inv_eq_right_inv (a := 1+X)
  · have hh := congrArg (map f) (invOfUnit_mul (1+X : PowerSeries R) 1 (by simp))
    rw [map_mul, map_one, map_add, map_one, map_X] at hh
    exact hh
  · exact mul_invOfUnit _ _ (by simp)
private theorem mapA (f : R →+* S) (u : R) : map f (aa u) = aa (f u) := by
  ext n; by_cases h : n=0 <;> simp [aa, coeff_map, h, map_ofNat]
private theorem mapB (f : R →+* S) (u : R) : map f (bb u) = bb (f u) := by
  ext n; by_cases h : n=0 <;> simp [bb, coeff_map, h, map_ofNat]
private theorem mapSlice (f : R →+* S) (u : R) (n : ℕ) : map f (slice u n) = slice (f u) n := by
  by_cases h : n=0 <;> simp [slice, h, mapInv, map_ofNat]
private theorem mapT (f : R →+* S) (u : R) : map (map f) (tt u) = tt (f u) := by
  apply PowerSeries.ext; intro m; apply PowerSeries.ext; intro n
  simp only [coeff_map, tt, coeff_mk, ← coeff_map f, mapSlice]
theorem mapDisc (f : R →+* S) (u : R) : map (map f) (disc u) = disc (f u) := by
  simp [disc, mapD, mapT, mapA, mapB, map_ofNat]
abbrev Base := Localization.Away (12 : ℤ)
private def lift12 (K : Type*) [Field K] (h : (12 : K) ≠ 0) : Base →+* K := IsLocalization.Away.lift (12 : ℤ) (g := Int.castRingHom K) (by simpa using h)
private theorem mapU (K : Type*) [Field K] (h : (12 : K) ≠ 0) : lift12 K h (IsLocalization.Away.invSelf (S := Base) (12 : ℤ)) = 1/12 := by
  have t := congrArg (lift12 K h) (IsLocalization.Away.mul_invSelf (S := Base) (12 : ℤ))
  simp only [map_mul, map_one, lift12, IsLocalization.Away.lift_eq, Int.coe_castRingHom, Int.cast_ofNat] at t
  apply (eq_div_iff h).2; rwa [mul_comm]
private theorem injectC : Function.Injective (lift12 ℂ (by norm_num)) := by
  unfold lift12 IsLocalization.Away.lift
  apply (IsLocalization.lift_injective_iff _).2
  intro a b
  constructor
  · intro h; simpa only [lift12, IsLocalization.Away.lift_eq] using congrArg (lift12 ℂ (by norm_num)) h
  · intro h; apply congrArg; exact Int.cast_injective (α := ℂ) h
theorem transfer {K : Type*} [Field K] (h : (12 : K) ≠ 0) (hc : disc (1/12 : ℂ) = 0) : disc (1/12 : K) = 0 := by
  let u := IsLocalization.Away.invSelf (S := Base) (12 : ℤ)
  have hz : disc u = 0 := by
    apply map_injective _ (map_injective _ injectC)
    rw [mapDisc, map_zero]; simpa [u, mapU] using hc
  rw [← mapU K h, ← mapDisc, show disc (IsLocalization.Away.invSelf (S := Base) (12 : ℤ)) = 0 from hz, map_zero]
theorem constants {K : Type*} [Field K] (h : (12 : K) ≠ 0) : -3 * (1/12 : K)^2 = -1/48 ∧ 2 * (1/12 : K)^3 = 1/864 := by
  have h4 : (4 : K) ≠ 0 := fun hz => h (by calc (12 : K) = 3*4 := by norm_num
                                                   _ = 0 := by rw [hz,mul_zero])
  have h48 : (48 : K) ≠ 0 := by rwa [show (48 : K) = 4*12 by norm_num, mul_ne_zero_iff, and_iff_right h4]
  have h6 : (6 : K) ≠ 0 := fun hz => h (by calc (12 : K) = 2*6 := by norm_num
                                                   _ = 0 := by rw [hz,mul_zero])
  have h864 : (864 : K) ≠ 0 := by rw [show (864 : K) = 6*12^2 by norm_num]; exact mul_ne_zero h6 (pow_ne_zero _ h)
  constructor <;> field_simp <;> ring
end
end V7.Lambert
open V7.Lambert in
theorem V7.lambertCubicTransfer (hc : V7.Lambert.disc (1/12 : ℂ) = 0) (p : ℕ) [Fact p.Prime] (hp : 3 < p) (A B : PowerSeries (ZMod p)) (hA : ∀ n, coeff n A = if n=0 then -1/48 else -5*(↑(∑ d ∈ n.divisors, d^3 : ℕ) : ZMod p)) (hB : ∀ n, coeff n B = if n=0 then 1/864 else -7*(↑(∑ d ∈ n.divisors, d^5 : ℕ) : ZMod p)/12) (T : PowerSeries (PowerSeries (ZMod p))) (hT : ∀ m n, coeff n (coeff m T) = coeff m (if n=0 then 1+X+C (1/12 : ZMod p)*X^2 else X^2*∑ d ∈ n.divisors, C (d : ZMod p)*((1+X)^d + ((1+X : PowerSeries (ZMod p)).invOfUnit 1)^d-2))) : ((1+X)*(X*derivative T-2*T))^2 = 4*(T^3+C A*X^4*T+C B*X^6) := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2<p)) ((ZMod.natCast_eq_zero_iff 2 p).1 h)
  have h3 : (3 : ZMod p) ≠ 0 := fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) hp) ((ZMod.natCast_eq_zero_iff 3 p).1 h)
  have h12 : (12 : ZMod p) ≠ 0 := by rw [show (12 : ZMod p) = 2^2*3 by norm_num]; exact mul_ne_zero (pow_ne_zero _ h2) h3
  have hA' : A = V7.Lambert.aa (1/12 : ZMod p) := by
    apply PowerSeries.ext; intro n; rw [hA, V7.Lambert.aa, coeff_mk, (constants h12).1]
  have hB' : B = V7.Lambert.bb (1/12 : ZMod p) := by
    apply PowerSeries.ext; intro n; rw [hB, V7.Lambert.bb, coeff_mk, (constants h12).2]; simp [div_eq_mul_inv]
  have hT' : T = tt (1/12 : ZMod p) := by
    apply PowerSeries.ext; intro m; apply PowerSeries.ext; intro n; simpa [tt, slice] using hT m n
  rw [hA', hB', hT']; exact sub_eq_zero.mp (transfer h12 hc)
