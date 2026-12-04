import Lemmas.CuspDiscRootData
import Lemmas.CuspPolynomialNorm
open Polynomial UpperHalfPlane ModularForm
namespace V7
noncomputable section
private theorem factorNF (d w b r : ℂ) (h : w*b=d*r) : C d * X - C (w*b) = C d * (X-C r) := by rw [h,mul_sub,map_mul]
private theorem scaledProd (p : ℕ) (Q : ℂ) (f : Fin (p+1) → Polynomial ℂ) : (∏ i : Fin p, C (Q^2)*f i.castSucc) * (C (Q^(p+1)) * f (Fin.last p)) = C (Q^(2*p+(p+1))) * ∏ i : Fin (p+1),f i := by
  rw [Fin.prod_univ_castSucc f,Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,←map_pow,←pow_mul,pow_add Q (2*p) (p+1),map_mul]; ring
private theorem rootSeriesPoly (p : ℕ) (hp : 0 < p) : ∃ T : Polynomial cuspDiscRing, ∀ z, T.map (cuspDiscEv z) = C (discriminant z ^ (2*p+(p+1))) * cuspRootPolynomial p z := by
  obtain ⟨q,W,E,U,B,ζ,t,hζ,ht,hpQ,hq,hW,hE,hU,hB⟩ := cuspDiscRootData p hp
  obtain ⟨N,hN⟩ := cuspPolynomialNorm p hp q (q^2) W B
  let L : Polynomial cuspDiscRing := C (q^(p+1))*X-C (((p:cuspDiscRing)^2*W)*E)
  let m := 2*p+(p+1)
  refine ⟨C (U^m)*(N*L),fun z => ?_⟩
  let ev := cuspDiscEv z
  let Q := cuspDiscQ z
  let f (i : Fin (p+1)) : Polynomial ℂ := X-C (cuspRoot p i z)
  have heq : ev q = t z ^ p := (hq z).trans (hpQ z).symm
  have hn : N.map ev = ∏ i : Fin p, C (Q^2)*f i.castSucc := by
    rw [hN ev ζ (t z) hζ (ht z) heq]
    apply Finset.prod_congr rfl; intro i _
    dsimp only [ev]; rw [map_pow,hq z,hW z,hB z i]
    apply factorNF
    simp only [cuspRoot,Fin.val_castSucc,ite_eq_right i.isLt.ne,mul_one]; ring
  have hl : L.map ev = C (Q^(p+1))*f (Fin.last p) := by
    simp only [L,Polynomial.map_sub,Polynomial.map_mul,map_C,map_X]
    have hexc : ev (((p:cuspDiscRing)^2*W)*E) = (p:ℂ)^2 * (cuspDiscQ z*w (aa z) (bb z)) * (cuspDiscQ z^p * g (aa (branch p (Fin.last p) z)) (bb (branch p (Fin.last p) z))) := by
      rw [map_mul,map_mul,map_pow,map_natCast]; rw [show ev W = _ from hW z,show ev E = _ from hE z]
    rw [hexc,show ev (q^(p+1)) = Q^(p+1) by rw [map_pow]; exact congrArg (·^(p+1)) (hq z)]
    apply factorNF
    simp only [cuspRoot,Fin.val_last,ite_true,Q,pow_succ]; ring
  change (C (U^m)*(N*L)).map ev = C (discriminant z^m)*∏ i, f i
  rw [Polynomial.map_mul,Polynomial.map_mul,map_C,map_pow,hn,hl,scaledProd]
  rw [←mul_assoc,←map_mul,←mul_pow]
  rw [show ev U * Q = discriminant z from hU z]
private lemma discWitness (x : cuspDiscRing) : ∃ A : PowerSeries R6, ∀ z : ℍ, HasSum (fun n => rc (A.coeff n)*cuspDiscQ z ^ n) (cuspDiscEv z x) := by
  obtain ⟨A,hA⟩ := x.property
  refine ⟨A,fun z => ?_⟩
  have H := hA z
  change HasSum (fun n => (PowerSeries.map rc A).coeff n * cuspDiscQ z ^ n) (x.val z) at H
  change HasSum _ (x.val z); simpa only [PowerSeries.coeff_map] using H
/-- The same power of Δ clears every coefficient, integrally, on all of ℍ. -/
theorem cuspPolynomialFourier (p : ℕ) [Fact p.Prime] (hp : 3 < p) : ∀ k : ℕ, cuspIntegralExpansion (fun z => (cuspRootPolynomial p z).coeff k) := by
  obtain ⟨T,hT⟩ := rootSeriesPoly p (by omega)
  intro k
  obtain ⟨A,hA⟩ := discWitness (T.coeff k)
  let m := 2*p+(p+1)
  refine ⟨m,fun n => A.coeff n,fun z => ?_⟩
  have hh := congrArg (fun P : Polynomial ℂ => P.coeff k) (hT z)
  change (T.map (cuspDiscEv z)).coeff k = (C (discriminant z ^m) * cuspRootPolynomial p z).coeff k at hh
  rw [coeff_map,coeff_C_mul,mul_comm (discriminant z^m)] at hh
  rw [← hh]; exact hA z
end
end V7
