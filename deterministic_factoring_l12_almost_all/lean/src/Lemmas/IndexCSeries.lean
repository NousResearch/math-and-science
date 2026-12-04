import Lemmas.IndexFIdentity
import Lemmas.ScalarHasseResidue
open UpperHalfPlane Polynomial
namespace V7
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
lemma idxMapEv {R S T:Type*} [CommRing R] [CommRing S] [CommRing T] (f:R→+*S) (e:S→+*T) (x:S) : e.comp (eval₂RingHom f x) = eval₂RingHom (e.comp f) (e x) := by ext a <;> simp
lemma idxHasseMap {R S:Type*} [CommRing R] [CommRing S] (f:R→+*S) (p:ℕ) (a b:R) : f (hasse p a b)=hasse p (f a) (f b) := by unfold hasse; rw [←coeff_map];simp
lemma idxHasseScalar {K:Type} [Field K] (p:ℕ) [Fact p.Prime] (hp:3<p) (h:PowerSeries (ZMod p)→+*K) : hasse p (h (seriesA p)) (h (seriesB p))=1 := by rw [←idxHasseMap,scalarHasseResidue p hp,map_one]
theorem indexCSeries (p:ℕ) [Fact p.Prime] (hp:3<p) (P:Polynomial (Polynomial R6)) (hP:CProduct p P) : ∃ (f:R6→+*ZMod p) (k:Type) (_:Field k) (i:ZMod p→+*k) (j gs ws:ℕ→R6), (∀ z:ℍ, HasSum (fun n => rc (j n)*(Q z)^n) (Q z*jp z) ∧ HasSum (fun n=>rc (gs n)*(Q z)^n) (Q z*g (aa z) (bb z)) ∧ HasSum (fun n=>rc (ws n)*(Q z)^n) (Q z*w (aa z) (bb z))) ∧ let H := fun c : ℕ→R6 => idxLaur (PowerSeries.map i (PowerSeries.map f (PowerSeries.mk c))); P.map (eval₂RingHom ((idxK.comp i).comp f) (H j)) = X^(p+1) - C ((H ws)^p * H gs) * X := by
  let ht := (Fact.out:p.Prime).pos
  obtain ⟨B,u,s,k,hk,e,i,f,hu,hs,he,hef⟩ := indexCoeffPlace p hp _ (Complex.isPrimitiveRoot_exp p ht.ne')
  letI : Field k := hk
  obtain ⟨j,gs,ws,hq⟩ := cuspNormalizedBranchSeries
  refine ⟨f,k,hk,i,j,gs,ws,hq,?_⟩
  let H := fun c : ℕ→R6 => idxLaur (PowerSeries.map i (PowerSeries.map f (PowerSeries.mk c)))
  let c := idxK.comp i
  letI : CharP (idxFrac k) p := charP_of_injective_ringHom c.injective p
  let jp' := fun z:ℍ => jp z
  let g' := fun z:ℍ => g (aa z) (bb z)
  let w' := fun z:ℍ => w (aa z) (bb z)
  have pack (a:ℕ→R6) (v:ℍ→ℂ) (ha : ∀ z,HasSum (fun n=>rc (a n)*(Q z)^n) (Q z*v z)) := idxBranchPacket u s e i f hu hs he hef (PowerSeries.mk a) v (by simpa using ha)
  obtain ⟨J,_,_,hJ,_,_,rJ,_,_⟩ := pack j jp' (fun z=>(hq z).1)
  obtain ⟨W,_,_,hW,_,_,rW,_,_⟩ := pack ws w' (fun z=>(hq z).2.2)
  obtain ⟨_,N,T,_,hN,hT,_,_,rT⟩ := pack gs g' (fun z=>(hq z).2.1)
  have h : P.map (eval₂RingHom (idxC u) J) = (∏ r:Fin p, (X-C (W*T r))) * (X-C (W*(p:idxLoc B)^2*N)) := by
    apply Polynomial.ext;intro n;apply idxAn_inj;funext z;change (idxAt B z) _ = (idxAt B z) _
    rw [←coeff_map,←coeff_map];apply congrArg (fun q:Polynomial ℂ => q.coeff n)
    rw [Polynomial.map_map,idxMapEv,idxAt_comp u hu];simp only [Polynomial.map_prod,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C];simp only [map_mul,map_pow,map_natCast]
    change P.map (eval₂RingHom rc (idxAn B J z)) = (∏ r:Fin p, (X-C (idxAn B W z)*C (idxAn B (T r) z))) * (X-C (idxAn B W z)*(p:ℂ[X])^2*C (idxAn B N z))
    simp only [hJ,hW,hT,hN];apply Polynomial.funext;intro v;rw [eval_map,hP _ (idxExc ht z).im_pos v, Fin.prod_univ_castSucc,eval_mul,eval_prod];simp only [eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_natCast];congr 1
    · apply Finset.prod_congr rfl;intro r _;simp [r.isLt.ne,g',w',idxExc,cuspBranchH]
    · simp [g',w',idxExc,cuspBranchH]
  have hr := congrArg (Polynomial.map (idxRed e)) h
  rw [Polynomial.map_map,idxMapEv,idxRed_comp u e i f hef] at hr
  simp only [Polynomial.map_prod,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C] at hr
  simp only [map_mul,map_natCast,map_pow,CharP.cast_eq_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul, C_0,sub_zero,rJ,rW,rT,Finset.prod_const, Finset.card_univ,Fintype.card_fin] at hr
  simp only [←C_pow,←C_mul] at hr
  change P.map (eval₂RingHom (c.comp f) ((H j)^p)) = (X-C ((H ws)^p*H gs))^p*X at hr
  have hφ : (frobenius (idxFrac k) p).comp (c.comp f) = c.comp f := by apply RingHom.ext;intro a;change (c (f a))^p=c (f a);rw [←map_pow,ZMod.pow_card]
  apply Polynomial.map_injective (frobenius (idxFrac k) p) (frobenius (idxFrac k) p).injective
  rw [Polynomial.map_map,idxMapEv,hφ];change P.map (eval₂RingHom (c.comp f) ((H j)^p)) = _
  rw [hr, sub_pow_char, ←C_pow];simp only [Polynomial.map_sub,Polynomial.map_pow,map_X,Polynomial.map_mul,map_C,frobenius_def];rw [pow_succ];ring
end
end V7
