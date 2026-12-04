import Lemmas.RootSaturation
open Polynomial
namespace V7
noncomputable section
private theorem cmFactor {p : ℕ} [Fact p.Prime] : (X^p-X : (ZMod p)[X]) = ∏ a : ZMod p, (X-C a) := by
  have hs : (X^p-X : (ZMod p)[X]).Splits := by simpa using FiniteField.splits_X_pow_card_sub_X (K:=ZMod p) p
  have hm : (X^p-X : (ZMod p)[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast (Fact.out : p.Prime).one_lt)
  have hr : (X^p-X : (ZMod p)[X]).roots = Finset.univ.val := by simpa using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  exact (hs.eq_prod_roots_of_monic hm).trans (by rw [hr]; rfl)

theorem cmSpecializeRoots {R B K κ ι : Type*} [CommRing R] [CommRing B] [Field K] [Field κ] [Fintype ι] {p : ℕ} [Fact p.Prime] (u : R →+* B) (e : B →+* K) (he : Function.Injective e) (red : B →+* κ) (f : R →+* ZMod p) (j : ZMod p →+* κ) (hcomp : red.comp u = j.comp f) (F : R[X]) (v : ι → B) (hc : (∏ i : ι, (X-C (e (v i)))^2) ∣ F.map (e.comp u)) (hf : F.map f = -((X^p-X)^2)) : ∃ t : ι → ZMod p, Function.Injective t ∧ ∀ i, j (t i) = red (v i) := by
  classical
  let G : B[X] := ∏ i : ι, (X-C (v i))^2
  have hm : G.Monic := by dsimp [G]; rw [Finset.prod_pow]; exact (monic_prod_X_sub_C v Finset.univ).pow _
  have hd : G ∣ F.map u := by
    apply (modByMonic_eq_zero_iff_dvd hm).mp
    apply map_injective e he
    rw [map_modByMonic e hm,Polynomial.map_zero,map_map]
    apply (modByMonic_eq_zero_iff_dvd (hm.map e)).mpr
    simpa only [G,Polynomial.map_prod,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C] using hc
  let s := Finset.univ.image j
  have H := map_dvd red hd
  rw [map_map,hcomp,← map_map,hf,Polynomial.map_neg,Polynomial.map_pow,cmFactor] at H
  have Hd : (∏ i : ι, (X-C (red (v i)))^2) ∣ ∏ a ∈ s, (X-C a)^2 := by
    change _ ∣ ∏ a ∈ Finset.univ.image j, _
    rw [Finset.prod_image j.injective.injOn,Finset.prod_pow (f:=fun a : ZMod p => X-C (j a))]
    simpa only [G,Polynomial.map_prod,Polynomial.map_pow,Polynomial.map_sub,map_X,map_C,dvd_neg] using H
  obtain ⟨hi,hs⟩ := rootSaturation s (fun i => red (v i)) Hd
  have hexx (i:ι) : ∃ a : ZMod p, j a = red (v i) := by simpa [s] using hs i
  choose t ht using hexx
  exact ⟨t, fun a b eq => hi ((ht a).symm.trans ((congrArg j eq).trans (ht b))), ht⟩
end
end V7
