import Lemmas.SpinModel

namespace F4Spin9InstantonObstruction

private noncomputable def tupleSet (k : ℕ) : IncTuple k ≃ {s : Finset (Fin 16) // s.card = k} where
  toFun t := ⟨Finset.univ.image t.val, by rw [Finset.card_image_of_injective _ t.property.injective]; simp⟩
  invFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  left_inv t := by
    apply Subtype.ext
    exact (Finset.orderEmbOfFin_unique _ (fun x => Finset.mem_image_of_mem _ (Finset.mem_univ x)) t.property).symm
  right_inv s := by
    apply Subtype.ext
    exact Finset.image_orderEmbOfFin_univ _ _

private theorem dim_forms (k : ℕ) : Module.finrank ℝ (Form k) = Nat.choose 16 k := by
  rw [finrank_euclideanSpace, Fintype.card_congr (tupleSet k), Fintype.card_finset_len, Fintype.card_fin]

theorem formDimensions : Module.finrank ℝ (Form 2) = 120 ∧ Module.finrank ℝ (Form 3) = 560 := by
  rw [dim_forms, dim_forms]
  decide

end F4Spin9InstantonObstruction
