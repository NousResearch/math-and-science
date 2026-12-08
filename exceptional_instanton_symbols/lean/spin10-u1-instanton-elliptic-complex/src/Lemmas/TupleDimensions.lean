import Lemmas.FrozenForms
namespace Spin10InstantonComplex
def tupleOrderEquiv (k : ℕ) : IncTuple k ≃ (Fin k ↪o Fin 32) where
  toFun t := OrderEmbedding.ofStrictMono t.val t.property
  invFun e := ⟨e, e.strictMono⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl

theorem tuple_dimensions (k : ℕ) : Module.finrank ℝ (Form k) = Nat.choose 32 k := by
  rw [finrank_euclideanSpace, ← Nat.card_eq_fintype_card, Nat.card_congr ((tupleOrderEquiv k).trans Set.powersetCard.ofFinEmbEquiv), Set.powersetCard.card, Nat.card_fin]
end Spin10InstantonComplex
