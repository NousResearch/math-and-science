import Mathlib
namespace V7
open Polynomial
variable {R : Type*} [CommRing R]
private theorem reflectPower {f : Polynomial R} {d : ℕ} (h : f.natDegree ≤ d) (m : ℕ) : reflect (m*d) (f^m) = (reflect d f)^m := by
  induction m with
  | zero => simp [reflect_one]
  | succ m ih => rw [Nat.succ_mul, pow_succ, reflect_mul _ _ (natDegree_pow_le.trans (Nat.mul_le_mul_left m h)) h, ih, pow_succ]
private theorem reflectCubic [Nontrivial R] (a b : R) : reflect 3 (X^3+C a*X+C b) = 1+C a*X^2+C b*X^3 := by
  rw [reflect_add, reflect_add, reflect_monomial, reflect_C, show (3 : ℕ) = 2+1 by decide, reflect_mul _ _ (F := 2) (G := 1) (by simp) (by simp), reflect_C, ← pow_one (X : Polynomial R), reflect_monomial]
  norm_num [revAt_le]
private theorem reflectHasse [Nontrivial R] (m : ℕ) (a b : R) : ((X^3+C a*X+C b)^m).coeff (2*m) = ((1+C a*X^4+C b*X^6)^m).coeff (2*m) := by
  let f : Polynomial R := X^3+C a*X+C b
  have hd : f.natDegree ≤ 3 := by
    dsimp [f]
    apply natDegree_add_le_of_degree_le _ (by simp)
    apply natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))
  have he : (expand R 2) (reflect 3 f) = 1+C a*X^4+C b*X^6 := by
    dsimp [f]; rw [reflectCubic]; simp [expand_X, ← pow_mul]
  change (f ^ m).coeff _ = _
  rw [← he, ← map_pow, show 2*m = m*2 by omega, coeff_expand_mul (by decide), ← reflectPower hd, coeff_reflect, revAt_le (by omega)]
  congr 1; omega
end V7
namespace V7
open PowerSeries
variable {R : Type*} [CommRing R]
theorem residueCoordinate (p : ℕ) [Fact p.Prime] [CharP R p] (u : PowerSeries R) (hu : constantCoeff u = 1) (F : Polynomial R) :
  coeff (p-1) (F.eval₂ C (X*u) * derivative (X*u)) = F.coeff (p-1) := by
  have hp := (Fact.out : Nat.Prime p).pos
  induction F using Polynomial.induction_on' with
  | add f g hf hg => simp only [Polynomial.eval₂_add, add_mul, map_add, Polynomial.coeff_add, hf, hg]
  | monomial n a =>
    rw [Polynomial.eval₂_monomial, mul_assoc, coeff_C_mul, Polynomial.coeff_monomial]
    have e : coeff (p-1) ((X*u)^n * derivative (X*u)) = if n = p-1 then 1 else 0 := by
      split_ifs with h
      · subst n
        rw [mul_pow, mul_assoc, mul_comm (X ^ (p-1)), coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff, map_mul, map_pow, hu, one_pow, one_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X]
        simp [hu]
      · by_cases hlt : n < p-1
        · have hv : IsUnit ((n+1 : ℕ) : R) := (CharP.isUnit_natCast_iff (R := R) (Fact.out : Nat.Prime p)).mpr (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
          have hD := coeff_derivative ((X*u)^(n+1)) (p-1)
          rw [show (p-1)+1 = p by omega] at hD
          have hc : ((p-1 : ℕ) : R) + 1 = 0 := by simpa only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero R p] using congrArg (fun t : ℕ => (t : R)) (show (p-1)+1=p by omega)
          rw [hc, mul_zero, Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, map_nsmul, nsmul_eq_mul] at hD
          exact hv.mul_right_inj.mp (by simpa using hD)
        · apply (X_pow_dvd_iff (n := p) (φ := (X*u)^n*derivative (X*u))).mp ?_ (p-1) (by omega)
          rw [mul_pow]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow X (by omega : p ≤ n)) _) _
    rw [e]; split_ifs <;> simp
private theorem frobCoeff (p : ℕ) [Fact p.Prime] [CharP R p] (D : PowerSeries R) (hD : constantCoeff D = 1) : coeff (p-1) ((1+X)^(p-1) * D^p) = 1 := by
  have : CharP (PowerSeries R) p := charP_of_injective_ringHom C_injective p
  have hp := (Fact.out : Nat.Prime p).pos
  have hd : X ∣ D-1 := X_dvd_iff.mpr (by simp [hD])
  have he := pow_dvd_pow_of_dvd hd p
  rw [sub_pow_char (p := p) D 1, one_pow] at he
  have hf : X ^ p ∣ (1+X)^(p-1)*(D^p-1) := dvd_mul_of_dvd_right he _
  have hh := X_pow_dvd_iff.mp hf (p-1) (by omega)
  rw [mul_sub, mul_one, map_sub, sub_eq_zero] at hh
  rw [hh]
  have h := Polynomial.coeff_one_add_X_pow R (p-1) (p-1)
  simpa only [← Polynomial.coeff_coe, Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X, Nat.choose_self, Nat.cast_one] using h
theorem hasseOfTateCoordinate [Nontrivial R] (p : ℕ) [Fact p.Prime] [CharP R p] (hp : 3 < p) (a b : R) (u : PowerSeries R) (hu : constantCoeff u = 1) (hODE : let z := X*u; ((1+X)*derivative z)^2 = 1+C a*z^4+C b*z^6) : ((Polynomial.X^3+Polynomial.C a*Polynomial.X+Polynomial.C b)^((p-1)/2)).coeff (p-1) = 1 := by
  let m := (p-1)/2
  obtain ⟨k, hk⟩ := (Fact.out : Nat.Prime p).odd_of_ne_two (by omega)
  have hm : 2*m = p-1 := by dsimp [m]; omega
  let z := X*u
  let D := derivative z
  have hc : constantCoeff D = 1 := by dsimp [D,z]; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_X]; simp [hu]
  change ((1+X)*D)^2 = 1+C a*z^4+C b*z^6 at hODE
  change ((Polynomial.X^3+Polynomial.C a*Polynomial.X+Polynomial.C b)^m).coeff (p-1) = 1
  rw [← hm, reflectHasse, hm, ← residueCoordinate p u hu]
  simp only [Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one]
  change (coeff (p-1)) ((1+C a*z^4+C b*z^6)^m * D) = 1
  rw [← hODE, ← pow_mul, hm, mul_pow, mul_assoc, ← pow_succ, show p-1+1=p by omega]
  exact frobCoeff p D hc
end V7
