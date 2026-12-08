import Lemmas.ModeSwapEntries
namespace E8So16InstantonComplex
open private pv both from Lemmas.AxisSymmetry
noncomputable section
lemma swForm (k : Sw) (g : Fin 120) : pullForms (swChange k) 2 (splitForm g) = (swFactor k g : ℂ) • splitForm (swMate k g) := by
  funext t; let f := (altCoords 2).symm (splitForm g)
  change altCoords 2 (f.compLinearMap (swChange k).toLinearMap) t = _
  rw [altCoords_eval,AlternatingMap.compLinearMap_apply]; change f (fun j => swChange k (csBasis (t.1 j))) = _
  simp_rw [sw_basis]; change f.toMultilinearMap (fun j => (swSgn k (splitMask (t.1 j)) : ℂ) • csBasis (swIdx k (t.1 j))) = _
  rw [MultilinearMap.map_smul_univ,Fin.prod_univ_two,smul_eq_mul]
  have he : (fun j => csBasis (swIdx k (t.1 j))) = pv (swIdx k (t.1 0)) (swIdx k (t.1 1)) := by funext l; fin_cases l <;> rfl
  have hn : swIdx k (t.1 0) ≠ swIdx k (t.1 1) := (swPerm k).injective.ne (t.2.injective.ne (by decide : (0:Fin 2) ≠ 1))
  rw [he]; change _ * f _ = _; rw [show f _ = _ from both _ _ hn g]
  change _ = (swFactor k g : ℂ) * (symEntry (swMate k g) (splitMask (t.1 0)) (splitMask (t.1 1)) : ℂ)
  exact_mod_cast swEntry k g (t.1 0) (t.1 1)
lemma swIdeal (k : Sw) : (splitIdeal 2).map (pullForms (swChange k) 2).toLinearMap = splitIdeal 2 := by
  apply Submodule.eq_of_le_of_finrank_le
  · change (Submodule.span ℂ (Set.range splitForm)).map _ ≤ Submodule.span ℂ (Set.range splitForm)
    rw [Submodule.map_span]; apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩; change pullForms (swChange k) 2 (splitForm g) ∈ _; rw [swForm]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))
  · exact ((pullForms (swChange k) 2).finrank_map_eq (splitIdeal 2)).ge
def swD (k : Sw) := Equiv.swap k.castSucc k.succ
lemma swQbit : ∀ (k : Sw) (a : Fin 128) (i : Fin 8), qbit (swIdx k a) i = qbit a (swD k i) := by decide +kernel
lemma sw_keep (k : Sw) (d : Bool) (w : Weight 4) (t : IncTuple 4) : quarticKeep d (w ∘ swD k) (reord (swPerm k) t) ↔ quarticKeep d w t := by
  have m (i : Fin 8) : mass (reord (swPerm k) t) i = mass t (swD k i) := by rw [reord_mass]; change (∑ j, qbit (swIdx k (t.val j)) i) = _; simp_rw [swQbit]; rfl
  have h0 (a : Fin 128) : swIdx k a ≠ 0 ↔ a ≠ 0 := by
    have h : swIdx k a ≠ swIdx k 0 ↔ a ≠ 0 := (swPerm k).injective.ne_iff
    simpa only [swIdx0] using h
  let σ := Tuple.sort ((swPerm k) ∘ t.val)
  have hlt : (∀ j, (reord (swPerm k) t).val j ≠ 0) ↔ (∀ j, t.val j ≠ 0) := by
    change (∀ j, swIdx k (t.val (σ j)) ≠ 0) ↔ _
    simp only [h0]; exact (σ.surjective.forall (p:=fun j => t.val j ≠ 0)).symm
  simp only [quarticKeep,notDeleted,hlt,m,Function.comp_apply]
  apply and_congr_right; intro _; exact ((swD k).surjective.forall (p:=fun i => mass t i = (w i).val)).symm
lemma quartic_swap_rank (k : Sw) (d : Bool) (w : Weight 4) : ((quarticBlockZ d (w ∘ swD k)).map (Int.cast : ℤ → ℂ)).rank = ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank := by
  rw [quartic_rank_filtered,quartic_rank_filtered]; exact monomial_filtered_rank (swChange k) (swPerm k) (fun i => (swSgn k (splitMask i) : ℂ)) (sw_basis k) (swIdeal k) _ _ (sw_keep k d w)
abbrev qRank (d : Bool) (w : Weight 4) := ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank
private def walk (x y : Fin 8) : List Sw := let a := min x.val y.val; let b := max x.val y.val; let L := (List.range (b-a)).map (fun i => Fin.ofNat 7 (a+i)); L ++ L.dropLast.reverse
private lemma walk_ok : ∀ x y i : Fin 8, (((walk x y).map swD).prod : Equiv.Perm (Fin 8)) i = Equiv.swap x y i := by decide +kernel
private lemma word_rank (L : List Sw) (d : Bool) (w : Weight 4) : qRank d (w ∘ (L.map swD).prod) = qRank d w := by
  induction L generalizing w with
  | nil => rfl
  | cons a t ih => exact (ih (w ∘ swD a)).trans (quartic_swap_rank a d w)
theorem quartic_perm_rank (σ : Equiv.Perm (Fin 8)) (d : Bool) (w : Weight 4) : qRank d (w ∘ σ) = qRank d w := by
  induction σ using Equiv.Perm.swap_induction_on generalizing w with
  | one => rfl
  | swap_mul f a b hab ih =>
    have he : ((walk a b).map swD).prod = Equiv.swap a b := Equiv.ext (walk_ok a b)
    exact (ih (w ∘ Equiv.swap a b)).trans (he ▸ word_rank (walk a b) d w)
end
end E8So16InstantonComplex
