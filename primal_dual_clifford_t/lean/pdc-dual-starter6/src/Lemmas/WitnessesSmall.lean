import Lemmas.Defs
import Lemmas.IsotropyFloor

private def mod5_4_pairs : List (Nat × Nat) := [(0, 1), (0, 4), (1, 4)]
private def mod5_4_gRows : List (List Nat) := [[4], [1], [0]]

private theorem mod5_4_pure_ok : checkPureBand 5 0 5 mod5_4_target = true := by decide +kernel
private theorem mod5_4_hdr_ok : checkInvHeader 5 3 mod5_4_pairs mod5_4_gRows = true := by decide +kernel
private theorem mod5_4_inv_ok : checkInvBand mod5_4_target mod5_4_pairs mod5_4_gRows 0 3 = true := by decide +kernel

theorem mod5_4_lower_bound_proof (cols : List Nat) (h : HasSameSignature 5 mod5_4_target cols) : 7 ≤ cols.length :=
  pure_cubic_lower_bound_single 5 3 (by decide) mod5_4_target cols mod5_4_pairs mod5_4_gRows
    h mod5_4_pure_ok mod5_4_hdr_ok mod5_4_inv_ok

private def tof_4_pairs : List (Nat × Nat) := [(0, 1), (0, 4), (1, 4), (2, 5), (2, 7), (3, 6), (3, 8), (5, 7), (6, 8)]
private def tof_4_gRows : List (List Nat) := [[4], [1], [0], [7], [5], [8], [6], [2], [3]]

private theorem tof_4_pure_ok : checkPureBand 11 0 11 tof_4_target = true := by decide +kernel
private theorem tof_4_hdr_ok : checkInvHeader 11 9 tof_4_pairs tof_4_gRows = true := by decide +kernel
private theorem tof_4_inv_ok : checkInvBand tof_4_target tof_4_pairs tof_4_gRows 0 9 = true := by decide +kernel

theorem tof_4_lower_bound_proof (cols : List Nat) (h : HasSameSignature 11 tof_4_target cols) : 19 ≤ cols.length :=
  pure_cubic_lower_bound_single 11 9 (by decide) tof_4_target cols tof_4_pairs tof_4_gRows
    h tof_4_pure_ok tof_4_hdr_ok tof_4_inv_ok

private def gf2p4_pairs : List (Nat × Nat) := [(0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (4, 8), (4, 9), (4, 10), (4, 11)]
private def gf2p4_gRows : List (List Nat) := [[8], [8, 9], [9, 10], [10, 11], [4, 5], [5, 6], [6, 7], [7], [0, 1], [1, 2], [2, 3], [3]]

private theorem gf2p4_pure_ok : checkPureBand 12 0 12 gf2p4_target = true := by decide +kernel
private theorem gf2p4_hdr_ok : checkInvHeader 12 12 gf2p4_pairs gf2p4_gRows = true := by decide +kernel
private theorem gf2p4_inv_ok : checkInvBand gf2p4_target gf2p4_pairs gf2p4_gRows 0 12 = true := by decide +kernel

theorem gf2p4_lower_bound_proof (cols : List Nat) (h : HasSameSignature 12 gf2p4_target cols) : 25 ≤ cols.length :=
  pure_cubic_lower_bound_single 12 12 (by decide) gf2p4_target cols gf2p4_pairs gf2p4_gRows
    h gf2p4_pure_ok gf2p4_hdr_ok gf2p4_inv_ok

private def gf2p5_pairs : List (Nat × Nat) := [(0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (0, 11), (0, 12), (0, 13), (0, 14), (5, 10), (5, 11), (5, 12), (5, 13), (5, 14)]
private def gf2p5_gRows : List (List Nat) := [[10, 13], [11], [10, 12, 13], [11, 13], [12, 14], [5, 7], [6, 8], [7, 9], [5, 7, 8], [9], [0, 2], [1, 3], [2, 4], [0, 2, 3], [4]]

private theorem gf2p5_pure_ok : checkPureBand 15 0 15 gf2p5_target = true := by decide +kernel
private theorem gf2p5_hdr_ok : checkInvHeader 15 15 gf2p5_pairs gf2p5_gRows = true := by decide +kernel
private theorem gf2p5_inv_ok : checkInvBand gf2p5_target gf2p5_pairs gf2p5_gRows 0 15 = true := by decide +kernel

theorem gf2p5_lower_bound_proof (cols : List Nat) (h : HasSameSignature 15 gf2p5_target cols) : 31 ≤ cols.length :=
  pure_cubic_lower_bound_single 15 15 (by decide) gf2p5_target cols gf2p5_pairs gf2p5_gRows
    h gf2p5_pure_ok gf2p5_hdr_ok gf2p5_inv_ok
