import Lemmas.CuspFourierPairExpand
import Lemmas.CuspFourierBranchParameters
import Lemmas.CuspProductAssembly
namespace V7
open UpperHalfPlane ModularForm
local notation "Q" => Function.Periodic.qParam 1
private lemma cancelDiagonalPowers (p : ℕ) (q D F E : ℂ) (hq : q ≠ 0) : (q^p*F)*(q^p*E)*(D/q)^(2*p) = F*E*D^(2*p) := by
  rw [div_pow,two_mul,pow_add q]; field_simp
private lemma normalizeDiff (p : ℕ) (hp : p ≠ 0) (x q f g : ℂ) (hx : x^p = q) : q*f-x^(p-1)*(x*g) = q*(f-g) := by rw [←mul_assoc,pow_sub_one_mul hp,hx,mul_sub]

private lemma diagonalFrac (p : ℕ) (hp : 0 < p) (J : PowerSeries R6)
    (hj : ∀ z : ℍ, (J,Q z * jp z) ∈ cuspEvaluationPairs (Q z))
    (z : ℍ) (ζ t : ℂ) (hζ : IsPrimitiveRoot ζ p) (ht : t^p = Q z)
    (hcast : ∀ i : Fin p, Q (cuspBranchH hp i.castSucc z) = ζ^i.val*t) (i : Fin p) :
    (PowerSeries.expand p hp.ne' J - PowerSeries.X^(p-1)*J, Q z * (jp z - jp (branch p i.castSucc z))) ∈ cuspEvaluationPairs (ζ^i.val*t) := by
  let x := ζ^i.val*t
  have hx : x^p = Q z := by dsimp [x]; rw [mul_pow,pow_right_comm ζ i.val p,hζ.pow_eq_one,one_pow,one_mul,ht]
  have he : (PowerSeries.expand p hp.ne' J,Q z*jp z) ∈ cuspEvaluationPairs x := by
    apply cuspFourierPairExpand; rw [hx]; exact hj z
  have hjx : (J,x*jp (branch p i.castSucc z)) ∈ cuspEvaluationPairs x := by
    dsimp only [x]; rw [←hcast i]; exact hj (cuspBranchH hp i.castSucc z)
  have hh := cuspFourierPairSub he (cuspFourierPairMul (cuspFourierPairPow (cuspFourierPairX x) (p-1)) hjx)
  rw [normalizeDiff p hp.ne' x _ _ _ hx] at hh
  exact hh

private lemma diagonalExc (p : ℕ) (hp : 0 < p) (J : PowerSeries R6)
    (hj : ∀ z : ℍ, (J,Q z * jp z) ∈ cuspEvaluationPairs (Q z)) (z : ℍ)
    (hlast : Q (cuspBranchH hp (Fin.last p) z) = (Q z)^p) :
    (PowerSeries.X^(p-1)*J-PowerSeries.expand p hp.ne' J,(Q z)^p*(jp z-jp (branch p (Fin.last p) z))) ∈ cuspEvaluationPairs (Q z) := by
  have he : (PowerSeries.expand p hp.ne' J,(Q z)^p*jp (branch p (Fin.last p) z)) ∈ cuspEvaluationPairs (Q z) := by
    apply cuspFourierPairExpand; rw [←hlast]; exact hj (cuspBranchH hp (Fin.last p) z)
  have hh := cuspFourierPairSub (cuspFourierPairMul (cuspFourierPairPow (cuspFourierPairX (Q z)) (p-1)) (hj z)) he
  rw [←mul_assoc,pow_sub_one_mul hp.ne',←mul_sub] at hh
  exact hh

private lemma getCoeffs {A : PowerSeries R6} {q a : ℂ} (h : (A,a) ∈ cuspEvaluationPairs q) : HasSum (fun n => rc (A.coeff n) * q^n) a := by
  change HasSum (fun n => (PowerSeries.map rc A).coeff n * q^n) a at h
  simpa only [PowerSeries.coeff_map] using h

/-- The diagonal product times Δ^(2p) has an integral Fourier series. -/
theorem cuspDiagonalFourier (p : ℕ) [Fact p.Prime] (hp : 3 < p) : cuspIntegralExpansion (fun z => cuspDiagonal p z) := by
  classical
  have hpos : 0 < p := by omega
  obtain ⟨j,g,w,h⟩ := cuspNormalizedBranchSeries
  let J := PowerSeries.mk j
  have hj (z : ℍ) : (J,Q z * jp z) ∈ cuspEvaluationPairs (Q z) := cuspFourierPairMk j (h z).1
  let E := PowerSeries.expand p hpos.ne' J
  let B := PowerSeries.X^(p-1)*J
  obtain ⟨N,hN⟩ := cuspRotatedSeries p hpos (fun n => (E-B).coeff n)
  obtain ⟨u,_,hu⟩ := cuspNormalizedDeltaSeries
  obtain ⟨d,hd⟩ := cuspRangeSeries (↑u)
  let D := PowerSeries.mk d
  have hD (z : ℍ) : (D,discriminant z / Q z) ∈ cuspEvaluationPairs (Q z) := by
    apply cuspFourierPairMk
    simp only [hd]; exact (hu z).1
  let S := N * (B-E) * D^(2*p)
  refine ⟨2*p,fun n => S.coeff n,fun z => ?_⟩
  obtain ⟨ζ,t,hζ,ht,hpQ,hcast,hlast⟩ := cuspFourierBranchParameters p hpos z
  let a (i : Fin p) := Q z * (jp z - jp (branch p i.castSucc z))
  have hnorm : (N,∏ i, a i) ∈ cuspEvaluationPairs (Q z) := by
    change HasSum (fun n => (PowerSeries.map rc N).coeff n * (Q z)^n) (∏ i, a i)
    rw [←hpQ]; apply hN ζ t a hζ ht
    intro i; exact getCoeffs (diagonalFrac p hpos J hj z ζ t hζ hpQ hcast i)
  let e := jp z - jp (branch p (Fin.last p) z)
  have hexc : (B-E,(Q z)^p*e) ∈ cuspEvaluationPairs (Q z) := diagonalExc p hpos J hj z hlast
  have hprod : (∏ i, a i) = (Q z)^p * (∏ i : Fin p, (jp z - jp (branch p i.castSucc z))) := by simp [a,Finset.prod_mul_distrib]
  have hval : (∏ i, a i) * ((Q z)^p*e) * (discriminant z / Q z)^(2*p) = cuspDiagonal p z * discriminant z ^ (2*p) := by
    rw [hprod,cuspDiagonal,Fin.prod_univ_castSucc]; exact cancelDiagonalPowers p _ _ _ _ (Function.Periodic.qParam_ne_zero _)
  rw [←hval]
  exact getCoeffs (cuspFourierPairMul (cuspFourierPairMul hnorm hexc) (cuspFourierPairPow (hD z) (2*p)))
end V7
