import Mathlib
open PowerSeries
namespace V7.Lambert
noncomputable section
variable {R : Type*} [CommRing R]
def torusUnit (R : Type*) [CommRing R] : (PowerSeries R)ˣ := ⟨1+X,(1+X : PowerSeries R).invOfUnit 1,mul_invOfUnit _ _ (by simp),invOfUnit_mul _ _ (by simp)⟩
def atUnit (R : Type*) [CommRing R] : LaurentPolynomial R →+* PowerSeries R := LaurentPolynomial.eval₂ C (torusUnit R)
private lemma polyAt (p : Polynomial R) : atUnit R (Polynomial.toLaurent p) = (Polynomial.taylorEquiv 1 p : Polynomial R) := by
  rw [atUnit,LaurentPolynomial.eval₂_toLaurent]
  change Polynomial.eval₂ C (1+X) p = ((Polynomial.taylor 1 p : Polynomial R) : PowerSeries R)
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq,Polynomial.eval₂_add]
  | monomial n a => rw [← Polynomial.C_mul_X_pow_eq_monomial]; simp [Polynomial.eval₂_mul,Polynomial.eval₂_pow,Polynomial.taylor_mul,Polynomial.taylor_pow,add_comm]
theorem laurentPoleRemoval (P : LaurentPolynomial R) (k : ℕ) (u : (PowerSeries R)ˣ) (hu : (u : PowerSeries R)=1+X) (h : X^k ∣ LaurentPolynomial.eval₂ C u P) : (LaurentPolynomial.T 1 - 1)^k ∣ P := by
  have he : u=torusUnit R := Units.ext hu
  subst u
  change X^k ∣ atUnit R P at h
  obtain ⟨l,p,hp⟩ := LaurentPolynomial.exists_T_pow P
  have tdiv : X^k ∣ atUnit R (Polynomial.toLaurent p) := by rw [hp,map_mul]; exact dvd_mul_of_dvd_left h _
  rw [polyAt] at tdiv
  have divpol : Polynomial.X^k ∣ Polynomial.taylorEquiv 1 p := Polynomial.X_pow_dvd_iff.mpr (fun n hn => by simpa only [Polynomial.coeff_coe] using (PowerSeries.X_pow_dvd_iff.mp tdiv n hn))
  have dp := map_dvd (Polynomial.taylorEquiv (-1 : R)).toRingHom divpol
  have em : Polynomial.taylorEquiv (-1:R) (Polynomial.taylorEquiv 1 p) = p := by simp [← Polynomial.taylorEquiv_symm]
  change Polynomial.taylorEquiv (-1:R) (Polynomial.X^k) ∣ Polynomial.taylorEquiv (-1:R) (Polynomial.taylorEquiv 1 p) at dp
  rw [em,map_pow] at dp
  have dx : Polynomial.taylorEquiv (-1:R) Polynomial.X = Polynomial.X-1 := by change Polynomial.taylor _ _ = _; simp [sub_eq_add_neg]
  rw [dx] at dp
  have e := map_dvd (Polynomial.toLaurent (R:=R)) dp
  rw [map_pow,map_sub,Polynomial.toLaurent_X,map_one,hp] at e
  have e2 := dvd_mul_of_dvd_left e (LaurentPolynomial.T (-(l:ℤ)))
  simpa only [mul_assoc, ← LaurentPolynomial.T_add,add_neg_cancel,LaurentPolynomial.T_zero,mul_one] using e2
end
end V7.Lambert
