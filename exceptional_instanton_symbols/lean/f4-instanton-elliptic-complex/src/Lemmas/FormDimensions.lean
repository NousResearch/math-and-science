import Lemmas.AlbertCore
namespace F4InstantonComplex

theorem form_dimensions (k : ℕ) : Module.finrank ℝ (Form k) = Nat.choose 26 k := by
  classical
  let e : IncTuple k ≃ {s : Finset (Fin 26) // s.card = k} :=
    { toFun := fun t => ⟨Finset.univ.image t.val, by simp [Finset.card_image_of_injective _ t.property.injective]⟩
      invFun := fun s => ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
      left_inv := fun t => Subtype.ext (Finset.orderEmbOfFin_unique _ (fun i => Finset.mem_image_of_mem t.val (Finset.mem_univ i)) t.property).symm
      right_inv := fun s => Subtype.ext (Finset.image_orderEmbOfFin_univ s.val s.property) }
  rw [finrank_euclideanSpace, Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]
end F4InstantonComplex
