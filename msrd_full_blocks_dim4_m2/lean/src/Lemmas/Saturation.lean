import Lemmas.TotalIncidences
import Lemmas.FiniteField45Certificate
import Lemmas.FieldOrders
import Lemmas.PackingArithmetic
import Lemmas.OddBracketParity

theorem srSaturation (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) {t : ℕ} (ht : 4 ≤ t) (U : Fin t → Submodule F (Fin 4 → K)) (h : SRWeights F K U) : t ≤ Fintype.card F-1 := by
  have h₂ : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hub := srPackingArithmetic h₂ ht (srPacking F K hd ht U h)
  by_contra hn
  have heq : t = Fintype.card F := by omega
  subst t
  by_cases hlarge : 8 ≤ Fintype.card F
  · exact srLarge F K hd hlarge U h
  have hnot := srNotSix F
  by_cases hseven : Fintype.card F = 7
  · exact srSeven F K hd (by rw [hseven]) ht U h
  obtain ⟨A, B, hg, hc⟩ := srProjections F K hd ht U h
  exact srSmall F K hd (by omega) A B hg hc
