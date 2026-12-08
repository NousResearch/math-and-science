import Lemmas.QuarticSwapRank
namespace E8So16InstantonComplex
open private walk walk_ok from Lemmas.QuarticSwapRank
noncomputable section
private def keepC {k} (d : Bool) (w : Weight k) (t : IncTuple k) := notDeleted d t ∧ ∀ i, mass t i = (w i).val
private lemma swapC {l} (k : Sw) (d : Bool) (w : Weight l) (t : IncTuple l) : keepC d (w ∘ swD k) (reord (swPerm k) t) ↔ keepC d w t := by
  have m (i : Fin 8) : mass (reord (swPerm k) t) i = mass t (swD k i) := by rw [reord_mass]; change (∑ j, qbit (swIdx k (t.val j)) i) = _; simp_rw [swQbit]; rfl
  have h0 (a : Fin 128) : swIdx k a ≠ 0 ↔ a ≠ 0 := by
    have h : swIdx k a ≠ swIdx k 0 ↔ a ≠ 0 := (swPerm k).injective.ne_iff
    simpa only [swIdx0] using h
  let σ := Tuple.sort ((swPerm k) ∘ t.val)
  have hlt : (∀ j, (reord (swPerm k) t).val j ≠ 0) ↔ (∀ j, t.val j ≠ 0) := by
    change (∀ j, swIdx k (t.val (σ j)) ≠ 0) ↔ _
    simp only [h0]; exact (σ.surjective.forall (p:=fun j => t.val j ≠ 0)).symm
  simp only [keepC,notDeleted,hlt,m,Function.comp_apply]
  apply and_congr_right; intro _; exact ((swD k).surjective.forall (p:=fun i => mass t i = (w i).val)).symm
private lemma filtRank (n : ℕ) (d : Bool) (w : Weight (n+2)) : (blockMatrix n d w).rank = Module.finrank ℂ ((splitIdeal (n+2)).map (rowFilter (keepC d w))) := by
  rw [Matrix.rank_eq_finrank_span_cols,projected_columns n]; rfl
lemma block_swap_rank (n : ℕ) (k : Sw) (d : Bool) (w : Weight (n+2)) : (blockMatrix n d (w ∘ swD k)).rank = (blockMatrix n d w).rank := by
  rw [filtRank,filtRank]; exact monomial_filtered_rank (swChange k) (swPerm k) (fun i => (swSgn k (splitMask i) : ℂ)) (sw_basis k) (swIdeal k) _ _ (swapC k d w)
private lemma wordC (n : ℕ) (L : List Sw) (d : Bool) (w : Weight (n+2)) : (blockMatrix n d (w ∘ (L.map swD).prod)).rank = (blockMatrix n d w).rank := by
  induction L generalizing w with
  | nil => rfl
  | cons a t ih => exact (ih (w ∘ swD a)).trans (block_swap_rank n a d w)
theorem block_perm_rank (n : ℕ) (σ : Equiv.Perm (Fin 8)) (d : Bool) (w : Weight (n+2)) : (blockMatrix n d (w ∘ σ)).rank = (blockMatrix n d w).rank := by
  induction σ using Equiv.Perm.swap_induction_on generalizing w with
  | one => rfl
  | swap_mul f a b hab ih =>
    have he : ((walk a b).map swD).prod = Equiv.swap a b := Equiv.ext (walk_ok a b)
    exact (ih (w ∘ Equiv.swap a b)).trans (he ▸ wordC n (walk a b) d w)
end
end E8So16InstantonComplex
