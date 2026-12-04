import Lemmas.IndexBranchPacket
open UpperHalfPlane Polynomial Filter
open scoped Topology
namespace V7
noncomputable section
local notation "Q" => fun z : ℍ => Function.Periodic.qParam 1 z
abbrev idxK {k:Type} [Field k] := (algebraMap (PowerSeries k) (idxFrac k)).comp PowerSeries.C
abbrev idxAt (B: Subring ℂ) (z:ℍ) := (Pi.evalRingHom (fun _ : ℍ => ℂ) z).comp (idxAn B)
lemma idxAt_comp {B:Subring ℂ} (u:R6→+*B) (hu:B.subtype.comp u=rc) (z:ℍ) : (idxAt B z).comp (idxC u)=rc := by ext a;exact (idxAnC u a z).trans (DFunLike.congr_fun hu a)
lemma idxRed_comp {B:Subring ℂ} {k:Type} [Field k] {p:ℕ} (u:R6→+*B) (e:B→+*k) (i:ZMod p→+*k) (f:R6→+*ZMod p) (hef:e.comp u=i.comp f) : (idxRed e).comp (idxC u)=(idxK.comp i).comp f := by ext a;exact (idxRedC u e a).trans (congrArg idxK (DFunLike.congr_fun hef a))
lemma idxEvalFrob {K:Type} [Field K] (p:ℕ) [Fact p.Prime] [CharP K p] (c:ZMod p→+*K) (P:Polynomial (ZMod p)) (x:K) : P.eval₂ c (x^p) = (P.eval₂ c x)^p := by
  have h := P.hom_eval₂ c (frobenius K p) x
  have hc : (frobenius K p).comp c=c := by ext a;simp [frobenius_def,←map_pow,ZMod.pow_card]
  rw [hc] at h;exact h.symm
lemma idxFrobInj (K:Type) [Field K] (p:ℕ) [Fact p.Prime] [CharP K p] : Function.Injective (fun x:K => x^p) := (frobenius K p).injective
theorem indexFIdentity (p:ℕ) [Fact p.Prime] (hp:3<p) (F:Polynomial R6) (hF:FProduct p F) : ∃ f:R6→+*ZMod p, F.map f = -((X^p-X)^2) := by
  let ht := (Fact.out:p.Prime).pos
  obtain ⟨B,u,s,k,hk,e,i,f,hu,hs,he,hef⟩ := indexCoeffPlace p hp _ (Complex.isPrimitiveRoot_exp p ht.ne')
  letI : Field k := hk
  obtain ⟨j,g,w,hq⟩ := cuspNormalizedBranchSeries
  let A := PowerSeries.mk j
  let J := idxLaur (PowerSeries.map i (PowerSeries.map f A))
  let c := idxK.comp i
  letI : CharP (idxFrac k) p := charP_of_injective_ringHom c.injective p
  have hA (z:ℍ) : HasSum (fun n => rc (A.coeff n)*(Q z)^n) (Q z*jp z) := by simpa [A] using (hq z).1
  obtain ⟨M,N,T,hM,hN,hT,rM,rN,rT⟩ := idxBranchPacket u s e i f hu hs he hef A (fun z=>jp z) hA
  have prodId : F.eval₂ (idxC u) M = (∏ r : Fin p, (M-T r))*(M-N) := by
    apply idxAn_inj; funext z;change (idxAt B z) _ = (idxAt B z) _
    rw [hom_eval₂,idxAt_comp u hu,map_mul,map_prod,map_sub]
    change F.eval₂ rc (idxAn B M z) = (∏ r:Fin p, idxAt B z (M-T r))*(idxAn B M z-idxAn B N z)
    simp only [map_sub];change _ = (∏ r:Fin p, (idxAn B M z - idxAn B (T r) z))*(idxAn B M z-idxAn B N z)
    simp only [hM,hT,hN];rw [hF _ (idxExc ht z).im_pos, Fin.prod_univ_castSucc];rfl
  have hR := congrArg (idxRed e) prodId
  rw [hom_eval₂,idxRed_comp u e i f hef,map_mul,map_prod,map_sub,rM,rN] at hR
  simp only [map_sub,rM,rT,Finset.prod_const, Finset.card_univ,Fintype.card_fin] at hR
  change F.eval₂ (c.comp f) (J^p) = (J^p-J)^p*(J^p-(J^p)^p) at hR
  let P : Polynomial (ZMod p) := -((X^p-X)^2)
  have hPol : (F.map f).eval₂ c (J^p) = P.eval₂ c (J^p) := by rw [eval₂_map,hR];change _ = (eval₂RingHom c (J^p)) (-((X^p-X)^2));rw [map_neg,map_pow,map_sub,map_pow,show (eval₂RingHom c (J^p)) X = J^p from eval₂_X ..,sub_pow_char];ring
  rw [idxEvalFrob,idxEvalFrob] at hPol
  have hJ0 := tendsto_atImInfty_of_hasSum_qExpansion (h:=1) (by norm_num) hA
  have h1 : j 0=1 := indexRcInj (by simpa [A] using (tendsto_nhds_unique hJ0 indexJPlead))
  have hne : PowerSeries.constantCoeff (PowerSeries.map i (PowerSeries.map f A)) ≠ 0 := by simp [←PowerSeries.coeff_zero_eq_constantCoeff_apply,A,h1]
  refine ⟨f, (Polynomial.map_injective i i.injective) ?_⟩
  apply indexPoleInjective _ hne
  change ((F.map f).map i).eval₂ idxK J = (P.map i).eval₂ idxK J
  exact ((F.map f).eval₂_map i idxK J).trans ((idxFrobInj _ p hPol).trans (P.eval₂_map i idxK J).symm)
end
end V7
