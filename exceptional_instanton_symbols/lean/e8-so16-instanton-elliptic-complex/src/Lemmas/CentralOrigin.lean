import Lemmas.CentralSeeds
namespace E8So16InstantonComplex.Central
open private monoValue from Lemmas.MonomialBlocks
noncomputable section
abbrev Origin := {t : IncTuple 4 // t.val 0 = 0}
def restrict0 : Space →ₗ[ℂ] (Origin → ℂ) := LinearMap.funLeft ℂ ℂ Subtype.val
lemma toOrigin (t : IncTuple 4) : (reord (xorPerm (t.val 0)) t).val 0 = 0 := by
  let p := xorPerm (t.val 0); let σ := Tuple.sort (p ∘ t.val)
  have he : (reord p t).val (σ.symm 0) = 0 := by change p (t.val (σ (σ.symm 0))) = 0; rw [σ.apply_symm_apply]; change xorIdx _ _ = 0; simp [xorIdx,unmask]
  exact le_antisymm (((reord p t).2.monotone (Fin.zero_le _)).trans_eq he) (Fin.zero_le _)
lemma trval (m : A) (t : IncTuple 4) : ∃ z : ℂ, ∀ u : Space, T m u t = z * u (reord (xorPerm m) t) := by change ∃ z : ℂ, ∀ u : CF 4, pullForms (xorChange m) 4 u t = _; exact monoValue (xorChange m) (xorPerm m) (fun _ => (1:ℂ)) (fun i => (xorChange_basis _ _).trans (one_smul _ _).symm) t
lemma ch_ne (c m : A) : ch c m ≠ 0 := by unfold ch chiZ symSgn; split <;> norm_num
lemma zero_of_origin (c : A) {u : Space} (hu : u ∈ Sector c) (h0 : restrict0 u = 0) : u=0 := by
  obtain ⟨v,_,rfl⟩ := hu
  funext t; let m := t.val 0
  let r : Origin := ⟨reord (xorPerm m) t,toOrigin t⟩
  have hz : P c v r.val = 0 := congrFun h0 r
  obtain ⟨z,hd⟩ := trval m t
  have he := congrFun (eigen c m v) t
  change T m (P c v) t = ch c m * P c v t at he
  rw [hd,show reord (xorPerm m) t = r.val from rfl,hz,mul_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (ch_ne _ _)
def originMatrix (c : A) : Matrix Origin (Fin 36) ℂ := fun r j => P c (seed j) r.val
lemma sector_origin_rank (c : A) : Module.finrank ℂ (Sector c) = (originMatrix c).rank := by
  let f := restrict0.domRestrict (Sector c)
  have inj : Function.Injective f := by apply (injective_iff_map_eq_zero _).mpr; intro x h; apply Subtype.ext; exact zero_of_origin c x.property h
  have H := (LinearMap.finrank_range_of_inj inj).symm
  rw [show LinearMap.range f = (Sector c).map restrict0 from LinearMap.range_domRestrict _ _,sector_seeds,Submodule.map_span,← Set.range_comp] at H
  rw [sector_seeds]; exact H.trans (Matrix.rank_eq_finrank_span_cols (originMatrix c)).symm
theorem origin_rank : qRank false W = ∑ c, (originMatrix c).rank := fourier_rank.trans (Finset.sum_congr rfl fun c _ => sector_origin_rank c)
end
end E8So16InstantonComplex.Central
