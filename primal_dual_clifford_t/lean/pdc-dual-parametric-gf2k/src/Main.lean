import Lemmas.Defs
import Lemmas.ParametricCore
import Lemmas.ConcreteGF

namespace PdcParametricGF

theorem gf2k_universal_seven_k_lower_bound
    (k : Nat) (hk : 1 ≤ k) (target cols : List Nat)
    (h_tri : IsTripartite k target)
    (h_nodiv : TensorNoZeroDivisors k target)
    (h_sig : HasSameSignature (3 * k) target cols) :
    7 * k ≤ cols.length :=
  gf2k_universal_seven_k_proof k hk target cols h_tri h_nodiv h_sig

theorem gf2k_universal_seven_k_plus_one_ge16
    (k : Nat) (hk : 16 ≤ k) (target cols : List Nat)
    (h_tri : IsTripartite k target)
    (h_nodiv : TensorNoZeroDivisors k target)
    (h_sig : HasSameSignature (3 * k) target cols) :
    7 * k + 1 ≤ cols.length :=
  gf2k_universal_seven_k_plus_one_proof k hk target cols h_tri h_nodiv h_sig

theorem gf2p2_beyond_iso (cols : List Nat) (h : HasSameSignature 6 gf2p2_target cols) :
    16 ≤ cols.length :=
  gf2p2_beyond_iso_proof cols h

theorem gf2p3_beyond_iso (cols : List Nat) (h : HasSameSignature 9 gf2p3_target cols) :
    21 ≤ cols.length :=
  gf2p3_beyond_iso_proof cols h

theorem gf2p4_beyond_iso (cols : List Nat) (h : HasSameSignature 12 gf2p4_target cols) :
    30 ≤ cols.length :=
  gf2p4_beyond_iso_proof cols h

theorem gf2p5_beyond_iso (cols : List Nat) (h : HasSameSignature 15 gf2p5_target cols) :
    36 ≤ cols.length :=
  gf2p5_beyond_iso_proof cols h

theorem gf2p6_beyond_iso (cols : List Nat) (h : HasSameSignature 18 gf2p6_target cols) :
    44 ≤ cols.length :=
  gf2p6_beyond_iso_proof cols h

end PdcParametricGF
