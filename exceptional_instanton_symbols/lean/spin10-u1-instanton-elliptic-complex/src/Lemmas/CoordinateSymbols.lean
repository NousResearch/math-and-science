import Lemmas.SplitGamma
namespace Spin10InstantonComplex
theorem axis_rank (k : Fin 4) (a : Fin 32) (h : Module.finrank ℂ (CF (k.val+1) ⧸ splitIdeal (k.val+1)) = quotientTarget k) (h' : Module.finrank ℂ (CF (k.val+1) ⧸ splitAug k.val (axis a)) = deletedTarget k) : splitGrow k.val (axis a) = symbolTarget k := by
  have p := (splitIdeal (k.val+1)).finrank_quotient_add_finrank
  have q := (splitAug k.val (axis a)).finrank_quotient_add_finrank
  have u : quotientTarget k = deletedTarget k + symbolTarget k := by fin_cases k <;> decide
  unfold splitGrow
  omega
end Spin10InstantonComplex
