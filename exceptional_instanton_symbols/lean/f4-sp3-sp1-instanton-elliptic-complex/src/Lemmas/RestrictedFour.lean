import Lemmas.RelQuarticRanks
import Lemmas.RelativeQuartic
namespace F4Sp3Sp1InstantonComplex
theorem restricted_four (i : Fin 28) : Module.finrank ℂ (C4a.map (erase i)) = 7416 := (RelQ.quartic_ranks_from_rows RelQ.allQuarticRows).2 i
end F4Sp3Sp1InstantonComplex
