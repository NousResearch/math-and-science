import Lemmas.WeightAxisReduction
import Lemmas.WeightBitDiagonal
namespace Spin10InstantonComplex

/-- Every nonzero coordinate gives its own lower bound, in every exterior degree. -/
theorem splitGrow_axis_le_of_ne (k : ℕ) (z : CV) (a : Fin 32) (ha : z a ≠ 0) :
    splitGrow k (axis a) ≤ splitGrow k z :=
  weightAxis_le k z a ha (splitGrow_bit_diagonal k)

theorem degenerate_rank (k : Fin 4) (z : CV) (hz : z ≠ 0)
    (h : ∀ a : Fin 32, symbolTarget k ≤ splitGrow k.val (axis a)) :
    symbolTarget k ≤ splitGrow k.val z := by
  obtain ⟨a, ha⟩ : ∃ a : Fin 32, z a ≠ 0 := by
    by_contra! hzero
    exact hz (funext hzero)
  exact (h a).trans (splitGrow_axis_le_of_ne k.val z a ha)
end Spin10InstantonComplex
