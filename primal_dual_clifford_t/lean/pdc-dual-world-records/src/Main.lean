import Lemmas.Defs
import Lemmas.WitnessH8
import Lemmas.WitnessQ2

namespace PdcDualRecords

theorem hamming_15_high_block8_lower_bound (cols : List Nat)
    (h : HasSameSignature 58 hamming_15_high_block8_target cols) : 87 ≤ cols.length :=
  hamming_15_high_block8_lower_bound_proof cols h

theorem qcla_mod_7_block2_lower_bound (cols : List Nat)
    (h : HasSameSignature 59 qcla_mod_7_block2_target cols) : 90 ≤ cols.length :=
  qcla_mod_7_block2_lower_bound_proof cols h

end PdcDualRecords
