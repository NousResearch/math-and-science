import Lemmas.QuarticSumSpaces
import Lemmas.QuarticHilbertFinish
namespace Spin10InstantonComplex
theorem split_hilbert (k : Fin 4) : Module.finrank ℂ (CF (k.val+1) ⧸ splitIdeal (k.val+1)) = quotientTarget k :=
  (hilbert_of_quartic_pair WQ.quartic_ideal_pair).1 k
end Spin10InstantonComplex
