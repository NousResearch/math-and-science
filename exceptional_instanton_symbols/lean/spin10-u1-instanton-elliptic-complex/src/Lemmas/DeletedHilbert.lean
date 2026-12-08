import Lemmas.QuarticSumSpaces
import Lemmas.QuarticHilbertFinish
namespace Spin10InstantonComplex
theorem deleted_hilbert (k : Fin 4) (a : Fin 32) : Module.finrank ℂ (CF (k.val+1) ⧸ splitAug k.val (axis a)) = deletedTarget k :=
  (hilbert_of_quartic_pair WQ.quartic_ideal_pair).2 k a
end Spin10InstantonComplex
