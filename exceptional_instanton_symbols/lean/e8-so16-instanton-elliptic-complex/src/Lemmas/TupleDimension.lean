import Lemmas.Model
namespace E8So16InstantonComplex
noncomputable def tupleSetEquiv {n k : ℕ} : {t : Fin k → Fin n // StrictMono t} ≃ {s : Finset (Fin n) // s.card = k} where
  toFun t := ⟨Finset.univ.image t.val, by rw [Finset.card_image_of_injective _ t.2.injective]; simp⟩
  invFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  left_inv t := by apply Subtype.ext; symm; apply Finset.orderEmbOfFin_unique _ _ t.2; intro i; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  right_inv s := Subtype.ext (Finset.image_orderEmbOfFin_univ _ _)
theorem form_dimension (k : ℕ) : Module.finrank ℝ (Form k) = Nat.choose 128 k := by
  rw [finrank_euclideanSpace, Fintype.card_congr (tupleSetEquiv (k:=k) (n:=128)), Fintype.card_finset_len, Fintype.card_fin]
end E8So16InstantonComplex
