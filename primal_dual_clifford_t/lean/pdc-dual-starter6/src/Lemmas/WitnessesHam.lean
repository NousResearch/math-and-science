import Lemmas.Defs
import Lemmas.IsotropyFloor

private def ham15_low_pairs : List (Nat × Nat) := [(8, 11), (8, 12), (11, 12), (11, 14), (11, 15), (11, 16), (11, 18), (11, 19), (11, 20), (11, 21), (11, 22), (11, 23), (11, 24), (11, 32), (11, 33), (12, 23), (14, 18), (21, 25), (21, 26), (21, 30), (21, 31), (21, 34), (21, 35), (21, 36), (21, 38), (21, 39), (21, 42), (21, 44), (21, 45), (21, 46), (21, 48), (23, 36), (36, 41), (36, 43), (36, 48)]
private def ham15_low_gRows : List (List Nat) := [[12], [13], [8], [18], [24], [23, 43], [14], [20], [19], [22], [21, 40], [15, 28], [15], [33], [32, 43], [15, 16, 28], [11, 13], [26], [25], [31], [30], [35], [34], [42], [39], [38], [36, 46], [45], [44], [42, 48], [46], [15, 28, 33, 37], [43], [15, 28, 33, 37, 41], [40]]

private theorem ham15_low_pure_b0 : checkPureBand 49 0 10 ham15_low_target = true := by decide +kernel
private theorem ham15_low_pure_b1 : checkPureBand 49 10 20 ham15_low_target = true := by decide +kernel
private theorem ham15_low_pure_b2 : checkPureBand 49 20 30 ham15_low_target = true := by decide +kernel
private theorem ham15_low_pure_b3 : checkPureBand 49 30 40 ham15_low_target = true := by decide +kernel
private theorem ham15_low_pure_b4 : checkPureBand 49 40 49 ham15_low_target = true := by decide +kernel

private theorem ham15_low_hdr_ok : checkInvHeader 49 35 ham15_low_pairs ham15_low_gRows = true := by decide +kernel
private theorem ham15_low_inv_b0 : checkInvBand ham15_low_target ham15_low_pairs ham15_low_gRows 0 10 = true := by decide +kernel
private theorem ham15_low_inv_b1 : checkInvBand ham15_low_target ham15_low_pairs ham15_low_gRows 10 20 = true := by decide +kernel
private theorem ham15_low_inv_b2 : checkInvBand ham15_low_target ham15_low_pairs ham15_low_gRows 20 30 = true := by decide +kernel
private theorem ham15_low_inv_b3 : checkInvBand ham15_low_target ham15_low_pairs ham15_low_gRows 30 35 = true := by decide +kernel

private theorem ham15_low_pure_all : ∀ a b : Fin 49, symTensorAt ham15_low_target a.val a.val b.val = false := by
  intro a b
  by_cases h0 : a.val < 10
  · exact pure_band_of_checkPureBand 49 0 10 ham15_low_target ham15_low_pure_b0 a b (by omega) h0
  by_cases h1 : a.val < 20
  · exact pure_band_of_checkPureBand 49 10 20 ham15_low_target ham15_low_pure_b1 a b (by omega) h1
  by_cases h2 : a.val < 30
  · exact pure_band_of_checkPureBand 49 20 30 ham15_low_target ham15_low_pure_b2 a b (by omega) h2
  by_cases h3 : a.val < 40
  · exact pure_band_of_checkPureBand 49 30 40 ham15_low_target ham15_low_pure_b3 a b (by omega) h3
  exact pure_band_of_checkPureBand 49 40 49 ham15_low_target ham15_low_pure_b4 a b (by omega) a.isLt

private theorem ham15_low_inv_all : ∀ l : Fin 35, ∃ lo hi, lo ≤ l.val ∧ l.val < hi ∧ checkInvBand ham15_low_target ham15_low_pairs ham15_low_gRows lo hi = true := by
  intro l
  by_cases h0 : l.val < 10
  · exact ⟨0, 10, by omega, h0, ham15_low_inv_b0⟩
  by_cases h1 : l.val < 20
  · exact ⟨10, 20, by omega, h1, ham15_low_inv_b1⟩
  by_cases h2 : l.val < 30
  · exact ⟨20, 30, by omega, h2, ham15_low_inv_b2⟩
  exact ⟨30, 35, by omega, l.isLt, ham15_low_inv_b3⟩

theorem ham15_low_lower_bound_proof (cols : List Nat) (h : HasSameSignature 49 ham15_low_target cols) : 71 ≤ cols.length :=
  pure_cubic_lower_bound_of_bands 49 35 (by decide) ham15_low_target cols ham15_low_pairs ham15_low_gRows
    h ham15_low_pure_all ham15_low_hdr_ok ham15_low_inv_all
