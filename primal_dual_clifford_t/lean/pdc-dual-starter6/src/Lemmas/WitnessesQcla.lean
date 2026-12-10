import Lemmas.Defs
import Lemmas.IsotropyFloor

private def qcla_pairs : List (Nat × Nat) := [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7), (6, 8), (6, 9), (6, 10), (6, 45), (6, 52), (7, 9), (10, 11), (10, 12), (12, 45), (13, 14), (13, 15), (13, 16), (13, 17), (13, 48), (13, 53), (14, 16), (17, 18), (17, 20), (19, 39), (19, 41), (21, 22), (21, 23), (21, 24), (21, 25), (21, 51), (21, 54), (22, 24), (25, 26), (25, 27), (27, 41), (27, 48), (28, 29), (28, 30), (28, 31), (28, 32), (28, 50), (28, 55), (29, 31), (32, 33), (32, 34), (34, 50), (39, 41), (39, 48)]
private def qcla_gRows : List (List Nat) := [[2], [1], [0], [5], [4], [3], [9], [10], [7], [8], [52], [45], [6], [12], [10, 11], [37], [16], [17], [14], [15], [53], [48], [13], [20], [17, 18], [41], [39], [24], [25], [22], [23], [54], [51], [21], [27], [25, 26], [47], [46], [31], [32], [29], [30], [55], [50], [28], [34], [32, 33], [43], [19], [49]]

private theorem qcla_pure_b0 : checkPureBand 61 0 10 qcla_adder_10_target = true := by decide +kernel
private theorem qcla_pure_b1 : checkPureBand 61 10 20 qcla_adder_10_target = true := by decide +kernel
private theorem qcla_pure_b2 : checkPureBand 61 20 30 qcla_adder_10_target = true := by decide +kernel
private theorem qcla_pure_b3 : checkPureBand 61 30 40 qcla_adder_10_target = true := by decide +kernel
private theorem qcla_pure_b4 : checkPureBand 61 40 50 qcla_adder_10_target = true := by decide +kernel
private theorem qcla_pure_b5 : checkPureBand 61 50 61 qcla_adder_10_target = true := by decide +kernel

private theorem qcla_hdr_ok : checkInvHeader 61 50 qcla_pairs qcla_gRows = true := by decide +kernel
private theorem qcla_inv_b0 : checkInvBand qcla_adder_10_target qcla_pairs qcla_gRows 0 10 = true := by decide +kernel
private theorem qcla_inv_b1 : checkInvBand qcla_adder_10_target qcla_pairs qcla_gRows 10 20 = true := by decide +kernel
private theorem qcla_inv_b2 : checkInvBand qcla_adder_10_target qcla_pairs qcla_gRows 20 30 = true := by decide +kernel
private theorem qcla_inv_b3 : checkInvBand qcla_adder_10_target qcla_pairs qcla_gRows 30 40 = true := by decide +kernel
private theorem qcla_inv_b4 : checkInvBand qcla_adder_10_target qcla_pairs qcla_gRows 40 50 = true := by decide +kernel

private theorem qcla_pure_all : ∀ a b : Fin 61, symTensorAt qcla_adder_10_target a.val a.val b.val = false := by
  intro a b
  by_cases h0 : a.val < 10
  · exact pure_band_of_checkPureBand 61 0 10 qcla_adder_10_target qcla_pure_b0 a b (by omega) h0
  by_cases h1 : a.val < 20
  · exact pure_band_of_checkPureBand 61 10 20 qcla_adder_10_target qcla_pure_b1 a b (by omega) h1
  by_cases h2 : a.val < 30
  · exact pure_band_of_checkPureBand 61 20 30 qcla_adder_10_target qcla_pure_b2 a b (by omega) h2
  by_cases h3 : a.val < 40
  · exact pure_band_of_checkPureBand 61 30 40 qcla_adder_10_target qcla_pure_b3 a b (by omega) h3
  by_cases h4 : a.val < 50
  · exact pure_band_of_checkPureBand 61 40 50 qcla_adder_10_target qcla_pure_b4 a b (by omega) h4
  exact pure_band_of_checkPureBand 61 50 61 qcla_adder_10_target qcla_pure_b5 a b (by omega) a.isLt

private theorem qcla_inv_all : ∀ l : Fin 50, ∃ lo hi, lo ≤ l.val ∧ l.val < hi ∧ checkInvBand qcla_adder_10_target qcla_pairs qcla_gRows lo hi = true := by
  intro l
  by_cases h0 : l.val < 10
  · exact ⟨0, 10, by omega, h0, qcla_inv_b0⟩
  by_cases h1 : l.val < 20
  · exact ⟨10, 20, by omega, h1, qcla_inv_b1⟩
  by_cases h2 : l.val < 30
  · exact ⟨20, 30, by omega, h2, qcla_inv_b2⟩
  by_cases h3 : l.val < 40
  · exact ⟨30, 40, by omega, h3, qcla_inv_b3⟩
  exact ⟨40, 50, by omega, l.isLt, qcla_inv_b4⟩

theorem qcla_adder_10_lower_bound_proof (cols : List Nat) (h : HasSameSignature 61 qcla_adder_10_target cols) : 101 ≤ cols.length :=
  pure_cubic_lower_bound_of_bands 61 50 (by decide) qcla_adder_10_target cols qcla_pairs qcla_gRows
    h qcla_pure_all qcla_hdr_ok qcla_inv_all
