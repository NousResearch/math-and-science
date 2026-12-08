import Lemmas.Frozen
namespace E6InstantonComplex

def tupleOrderEmbEquiv (k : ℕ) : IncTuple k ≃ (Fin k ↪o Fin 54) where
  toFun t := OrderEmbedding.ofStrictMono t.1 t.2
  invFun e := ⟨e, e.strictMono⟩
  left_inv _ := rfl
  right_inv _ := by ext; rfl

theorem formFinrank (k : ℕ) : Module.finrank ℝ (Form k) = Nat.choose 54 k := by
  classical
  rw [finrank_euclideanSpace, ← Nat.card_eq_fintype_card]
  rw [Nat.card_congr ((tupleOrderEmbEquiv k).trans Set.powersetCard.ofFinEmbEquiv), Set.powersetCard.card, Nat.card_fin]
end E6InstantonComplex
