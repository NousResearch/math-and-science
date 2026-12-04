import Lemmas.IndexCSeries
open Polynomial UpperHalfPlane Filter
namespace V7
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
lemma idxUniqueReduction {R:Type*} [CommRing R] (f g:R6→+*R) : f=g := by apply IsLocalization.ringHom_ext (.powers (6:ℤ));exact Subsingleton.elim _ _
lemma idxDescendShape {R K:Type*} [CommRing R] [CommRing K] (e:R→+*K) (he:Function.Injective e) (P:Polynomial R) (n:ℕ) (hn:1<n) (d:K) (h:P.map e=X^n-C d*X) : P=X^n + C (P.coeff 1)*X ∧ e (P.coeff 1) = -d := by
  have h1 := congrArg (fun q:Polynomial K => q.coeff 1) h
  simp only [coeff_map,coeff_sub,coeff_X_pow,if_neg (Ne.symm (Nat.ne_of_gt hn)), C_mul_X_eq_monomial,coeff_monomial,ite_true,zero_sub] at h1
  refine ⟨(map_injective e he) ?_, h1⟩
  rw [h,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_X,map_C,h1,map_neg];ring
lemma idxSubstInj {p:ℕ} [Fact p.Prime] {k:Type} [Field k] (i:ZMod p→+*k) (f:R6→+*ZMod p) (j:ℕ→R6) (hj:∀ z:ℍ, HasSum (fun n=>rc (j n)*(Q z)^n) (Q z*jp z)) : Function.Injective (eval₂RingHom (idxK.comp i) (idxLaur (PowerSeries.map i (PowerSeries.map f (PowerSeries.mk j))))) := by
  have hJ0 := tendsto_atImInfty_of_hasSum_qExpansion (h:=1) (by norm_num) hj
  have h1 : j 0=1 := indexRcInj (by simpa using (tendsto_nhds_unique hJ0 indexJPlead))
  have hne : PowerSeries.constantCoeff (PowerSeries.map i (PowerSeries.map f (PowerSeries.mk j))) ≠ 0 := by simp [←PowerSeries.coeff_zero_eq_constantCoeff_apply,h1]
  intro A B h;apply Polynomial.map_injective i i.injective;apply indexPoleInjective _ hne
  exact ((A.eval₂_map i idxK _).trans (h.trans (B.eval₂_map i idxK _).symm))
set_option maxHeartbeats 600000 in
theorem indexCShape (p:ℕ) [Fact p.Prime] (hp:3<p) (P:Polynomial (Polynomial R6)) (hP:CProduct p P) (f:R6→+*ZMod p) : P.map (Polynomial.mapRingHom f) = X^(p+1) + C ((P.coeff 1).map f)*X := by
  obtain ⟨f',k,hk,i,j,gs,ws,hq,hr⟩ := indexCSeries p hp P hP
  letI : Field k := hk
  obtain rfl := idxUniqueReduction f' f
  let H := fun c : ℕ→R6 => idxLaur (PowerSeries.map i (PowerSeries.map f' (PowerSeries.mk c)))
  let e := eval₂RingHom (idxK.comp i) (H j)
  have hcomp : e.comp (Polynomial.mapRingHom f') = eval₂RingHom ((idxK.comp i).comp f') (H j) := by apply RingHom.ext;intro b;exact b.eval₂_map f' _ _
  have hr' : (P.map (Polynomial.mapRingHom f')).map e = X^(p+1)-C ((H ws)^p*H gs)*X := by rw [Polynomial.map_map,hcomp];exact hr
  have H' := idxDescendShape e (idxSubstInj i f' j (fun z=>(hq z).1)) _ (p+1) (by omega) _ hr'
  simpa only [coeff_map,Polynomial.coe_mapRingHom] using H'.1
end
end V7
