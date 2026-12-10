import Lemmas.Defs
import Lemmas.WitnessGF9
import Lemmas.WitnessGF10

namespace PdcPrimalGFExt

theorem gf2p9_primal_upper_bound :
    ∃ cols : List Nat, cols.length = 139 ∧ HasSameSignature 27 gf2p9_target cols :=
  gf2p9_primal_proof

theorem gf2p10_primal_upper_bound :
    ∃ cols : List Nat, cols.length = 169 ∧ HasSameSignature 30 gf2p10_target cols :=
  gf2p10_primal_proof

end PdcPrimalGFExt
