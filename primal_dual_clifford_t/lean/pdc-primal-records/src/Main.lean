import Lemmas.Defs
import Lemmas.PrimalSmall
import Lemmas.PrimalHam
import Lemmas.PrimalQcla
import Lemmas.PrimalRec1
import Lemmas.PrimalRec2

namespace PdcPrimal

theorem mod5_4_upper_bound :
    ∃ cols : List Nat, cols.length = 7 ∧ HasSameSignature 5 mod5_4_target cols :=
  mod5_4_upper_bound_proof

theorem tof_4_upper_bound :
    ∃ cols : List Nat, cols.length = 19 ∧ HasSameSignature 11 tof_4_target cols :=
  tof_4_upper_bound_proof

theorem gf2p4_mult_upper_bound :
    ∃ cols : List Nat, cols.length = 39 ∧ HasSameSignature 12 gf2p4_mult_target cols :=
  gf2p4_mult_upper_bound_proof

theorem gf2p5_mult_upper_bound :
    ∃ cols : List Nat, cols.length = 59 ∧ HasSameSignature 15 gf2p5_mult_target cols :=
  gf2p5_mult_upper_bound_proof

theorem ham15_low_upper_bound :
    ∃ cols : List Nat, cols.length = 73 ∧ HasSameSignature 49 ham15_low_target cols :=
  ham15_low_upper_bound_proof

theorem qcla_adder_10_upper_bound :
    ∃ cols : List Nat, cols.length = 107 ∧ HasSameSignature 61 qcla_adder_10_target cols :=
  qcla_adder_10_upper_bound_proof

theorem hamming_15_high_block8_upper_bound :
    ∃ cols : List Nat, cols.length = 95 ∧ HasSameSignature 58 hamming_15_high_block8_target cols :=
  hamming_15_high_block8_upper_bound_proof

theorem qcla_mod_7_block2_upper_bound :
    ∃ cols : List Nat, cols.length = 100 ∧ HasSameSignature 59 qcla_mod_7_block2_target cols :=
  qcla_mod_7_block2_upper_bound_proof

end PdcPrimal
