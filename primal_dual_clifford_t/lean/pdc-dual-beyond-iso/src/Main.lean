import Lemmas.Defs
import Lemmas.Witnesses

/-- Beyond-isotropy T-count lower bound for `gf2^4_mult`: beats the isotropy floor `25` by +5 via slice-rank minimum distance + self-orthogonal residual Hamming sphere packing. -/
theorem gf2p4_beyond_isotropy_lower_bound (cols : List Nat) (h : HasSameSignature 12 gf2p4_target cols) : 30 ≤ cols.length :=
  gf2p4_beyond_isotropy_proof cols h

/-- Beyond-isotropy T-count lower bound for `gf2^5_mult`: beats the isotropy floor `31` by +5 via slice-rank minimum distance + 2-step self-orthogonal residual Hamming sphere packing. -/
theorem gf2p5_beyond_isotropy_lower_bound (cols : List Nat) (h : HasSameSignature 15 gf2p5_target cols) : 36 ≤ cols.length :=
  gf2p5_beyond_isotropy_proof cols h
