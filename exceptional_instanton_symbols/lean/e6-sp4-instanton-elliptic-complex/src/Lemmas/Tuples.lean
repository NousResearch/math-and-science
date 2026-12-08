import Lemmas.Frozen
namespace E6Sp4InstantonComplex
noncomputable def tupleSetEquiv (n k : ℕ) : {t : Fin k → Fin n // StrictMono t} ≃ {s : Finset (Fin n) // s.card=k} where
  toFun t := ⟨Finset.univ.image t.val,by rw [Finset.card_image_of_injective _ t.property.injective]; simp⟩
  invFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  left_inv t := by
    apply Subtype.ext; symm; apply Finset.orderEmbOfFin_unique _ _ t.property
    intro j; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  right_inv s := Subtype.ext (s.val.image_orderEmbOfFin_univ s.property)
theorem form_dims (k : ℕ) : Module.finrank ℝ (Form k) = Nat.choose 42 k := by
  rw [finrank_euclideanSpace, Fintype.card_congr (tupleSetEquiv 42 k), Fintype.card_finset_len, Fintype.card_fin]
end E6Sp4InstantonComplex
