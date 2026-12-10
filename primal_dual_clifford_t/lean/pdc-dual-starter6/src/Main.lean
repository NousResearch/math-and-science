import Lemmas.Defs
import Lemmas.WitnessesSmall
import Lemmas.WitnessesHam
import Lemmas.WitnessesQcla

/-- Exact T-count lower bound for `mod5_4`: every parity decomposition with the same signature tensor has length at least `7`. -/
theorem mod5_4_lower_bound (cols : List Nat) (h : HasSameSignature 5 mod5_4_target cols) : 7 ≤ cols.length :=
  mod5_4_lower_bound_proof cols h

/-- Exact T-count lower bound for `tof_4`: every parity decomposition with the same signature tensor has length at least `19`. -/
theorem tof_4_lower_bound (cols : List Nat) (h : HasSameSignature 11 tof_4_target cols) : 19 ≤ cols.length :=
  tof_4_lower_bound_proof cols h

/-- Exact T-count lower bound for `gf2^4_mult`: every parity decomposition with the same signature tensor has length at least `25`. -/
theorem gf2p4_lower_bound (cols : List Nat) (h : HasSameSignature 12 gf2p4_target cols) : 25 ≤ cols.length :=
  gf2p4_lower_bound_proof cols h

/-- Exact T-count lower bound for `gf2^5_mult`: every parity decomposition with the same signature tensor has length at least `31`. -/
theorem gf2p5_lower_bound (cols : List Nat) (h : HasSameSignature 15 gf2p5_target cols) : 31 ≤ cols.length :=
  gf2p5_lower_bound_proof cols h

/-- Exact T-count lower bound for `ham15-low`: every parity decomposition with the same signature tensor has length at least `71`. -/
theorem ham15_low_lower_bound (cols : List Nat) (h : HasSameSignature 49 ham15_low_target cols) : 71 ≤ cols.length :=
  ham15_low_lower_bound_proof cols h

/-- Exact T-count lower bound for `qcla_adder_10`: every parity decomposition with the same signature tensor has length at least `101`. -/
theorem qcla_adder_10_lower_bound (cols : List Nat) (h : HasSameSignature 61 qcla_adder_10_target cols) : 101 ≤ cols.length :=
  qcla_adder_10_lower_bound_proof cols h
