import Lemmas.SplitModel
namespace E8So16InstantonComplex
noncomputable section

theorem quadratic_block_assembly (d : Bool) (wt : Fin 120 → Weight 2)
    (hh : ∀ g t, splitForm g t ≠ 0 → ∀ i, mass t i = (wt g i).val)
    (hli : LinearIndependent ℂ (fun g => rowFilter (notDeleted d) (splitForm g))) : blockTotal 2 d = 120 := by
  classical
  let v := fun g => rowFilter (notDeleted d) (splitForm g)
  have hw (w : Weight 2) : (splitIdeal 2).map (rowFilter (fun t => notDeleted d t ∧ ∀ i, mass t i = (w i).val)) = Submodule.span ℂ (Set.range (fun g : {g // wt g = w} => v g.val)) := by
    change (Submodule.span ℂ (Set.range splitForm)).map _ = _
    rw [Submodule.map_span]
    have he (g : Fin 120) : (rowFilter (fun t => notDeleted d t ∧ ∀ i, mass t i = (w i).val)) (splitForm g) = if wt g = w then v g else 0 := by
      ext t
      by_cases hg : splitForm g t = 0
      · by_cases h : wt g = w <;> simp [h,rowFilter,v,hg]
      · have hx : (∀ i, mass t i = (w i).val) ↔ wt g = w := by
          constructor
          · intro h; funext i; exact Fin.ext ((hh g t hg i).symm.trans (h i))
          · rintro rfl; exact hh g t hg
        by_cases h : wt g = w <;> simp [h, hx, rowFilter, v]
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
      rw [he]; split_ifs with h
      · exact Submodule.subset_span ⟨⟨g,h⟩,rfl⟩
      · exact Submodule.zero_mem _
    · rintro _ ⟨⟨g,h⟩,rfl⟩
      apply Submodule.subset_span
      exact ⟨_, ⟨g,rfl⟩, by simpa [h] using he g⟩
  calc
    blockTotal 2 d = ∑ w : Weight 2, Fintype.card {g // wt g = w} := by
      unfold blockTotal
      apply Finset.sum_congr rfl; intro w _
      rw [hw]; apply finrank_span_eq_card
      exact hli.comp _ Subtype.val_injective
    _ = 120 := by rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv wt), Fintype.card_fin]
end
end E8So16InstantonComplex
