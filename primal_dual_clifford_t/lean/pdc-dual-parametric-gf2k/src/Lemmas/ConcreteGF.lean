import Lemmas.ParametricCore

namespace PdcParametricGF

-- Concrete GF(2^k) beyond-isotropy bounds for k = 2, 3, 4, 5, 6

private def gf2p2_M : Array Nat := #[1, 2, 11, 4, 44, 16]
private def gf2p2_tri_target : List Nat := [
  59, 52, 11, 31, 7, 57, 9, 17,
  23, 63, 60, 1, 4, 16, 28, 21,
  53
]
private lemma gf2p2_map_eq : gf2p2_target.map (applyLinear 6 gf2p2_M) = gf2p2_tri_target := by decide +kernel
private def gf2p2_tbl : List (List (List Bool)) := [
  [[true, false], [false, true]],
  [[true, true], [true, false]]
]
private def gf2p2_invs : Array (Array (Array Bool)) := #[
  #[],
  #[#[true, false], #[false, true]],
  #[#[false, true], #[true, true]],
  #[#[true, true], #[true, false]]
]
private lemma gf2p2_tri : checkTripartite 2 gf2p2_tri_target = true := by decide +kernel
private lemma gf2p2_tbl_eq : sliceTable 2 gf2p2_tri_target = gf2p2_tbl := by decide +kernel
private lemma gf2p2_inv_ok : checkInvWitness 2 gf2p2_tbl gf2p2_invs = true := by decide +kernel
private lemma gf2p2_res1 : (List.range 16).all (fun n => checkRes1Fail n 6 6) = true := by decide +kernel

theorem gf2p2_beyond_iso_proof (cols : List Nat) (h : HasSameSignature 6 gf2p2_target cols) :
    16 ≤ cols.length := by
  have hmap := hasSameSignature_mapLinear 6 gf2p2_M gf2p2_target cols h
  rw [gf2p2_map_eq] at hmap
  obtain ⟨C, hk, hso, hd⟩ := tripartite_slice_rank_code 2 (by decide) gf2p2_tri_target
    (cols.map (applyLinear 6 gf2p2_M)) hmap
    (tripartite_of_checkTripartite 2 (by decide) gf2p2_tri_target gf2p2_tri)
    (nodiv_zmod2_of_invWitness 2 gf2p2_tri_target gf2p2_tbl gf2p2_invs gf2p2_tbl_eq gf2p2_inv_ok)
  have h16 := code_ge_of_res1Fail C 6 6 16 (by omega) (by omega) hk hso hd gf2p2_res1
  simpa [Fintype.card_fin, List.length_map] using h16

private def gf2p3_M : Array Nat := #[1, 2, 4, 21, 54, 8, 257, 130, 64]
private def gf2p3_tri_target : List Nat := [
  444, 211, 108, 420, 100, 369, 497, 236,
  280, 188, 379, 457, 347, 162, 482, 147,
  155, 272, 146, 220, 450, 329, 24, 258,
  274, 251, 64, 80, 156
]
private lemma gf2p3_map_eq : gf2p3_target.map (applyLinear 9 gf2p3_M) = gf2p3_tri_target := by decide +kernel
private def gf2p3_tbl : List (List (List Bool)) := [
  [[true, true, false], [false, true, false], [false, false, true]],
  [[true, false, false], [false, true, true], [true, true, false]],
  [[true, true, true], [true, false, true], [true, false, false]]
]
private def gf2p3_invs : Array (Array (Array Bool)) := #[
  #[],
  #[#[true, false, false], #[true, true, false], #[false, false, true]],
  #[#[true, true, true], #[false, false, true], #[false, true, true]],
  #[#[true, true, false], #[true, false, true], #[true, false, false]],
  #[#[false, true, false], #[false, true, true], #[true, false, true]],
  #[#[true, false, true], #[false, true, false], #[true, true, false]],
  #[#[false, false, true], #[true, false, false], #[true, true, true]],
  #[#[false, true, true], #[true, true, true], #[false, true, false]]
]
private lemma gf2p3_tri : checkTripartite 3 gf2p3_tri_target = true := by decide +kernel
private lemma gf2p3_tbl_eq : sliceTable 3 gf2p3_tri_target = gf2p3_tbl := by decide +kernel
private lemma gf2p3_inv_ok : checkInvWitness 3 gf2p3_tbl gf2p3_invs = true := by decide +kernel

theorem gf2p3_beyond_iso_proof (cols : List Nat) (h : HasSameSignature 9 gf2p3_target cols) :
    21 ≤ cols.length := by
  have hmap := hasSameSignature_mapLinear 9 gf2p3_M gf2p3_target cols h
  rw [gf2p3_map_eq] at hmap
  have h21 := gf2k_universal_seven_k_proof 3 (by omega) gf2p3_tri_target
    (cols.map (applyLinear 9 gf2p3_M))
    (tripartite_of_checkTripartite 3 (by decide) gf2p3_tri_target gf2p3_tri)
    (nodiv_bool_of_invWitness 3 gf2p3_tri_target gf2p3_tbl gf2p3_invs gf2p3_tbl_eq gf2p3_inv_ok)
    hmap
  simpa [List.length_map] using h21

private def gf2p4_tbl : List (List (List Bool)) := [
  [[true, true, true, true], [false, true, true, true], [false, false, true, true], [false, false, false, true]],
  [[false, true, true, true], [false, false, true, true], [false, false, false, true], [true, false, false, false]],
  [[false, false, true, true], [false, false, false, true], [true, false, false, false], [false, true, false, false]],
  [[false, false, false, true], [true, false, false, false], [false, true, false, false], [false, false, true, false]]
]
private def gf2p4_invs : Array (Array (Array Bool)) := #[
  #[],
  #[#[true, false, false, false], #[true, true, false, false], #[false, true, true, false], #[false, false, true, true]],
  #[#[false, true, false, false], #[false, true, true, false], #[false, false, true, true], #[true, false, false, false]],
  #[#[true, false, false, true], #[false, true, false, false], #[false, false, true, false], #[false, false, false, true]],
  #[#[false, false, true, false], #[false, false, true, true], #[true, false, false, false], #[false, true, false, false]],
  #[#[false, true, true, true], #[true, true, false, true], #[true, true, true, true], #[true, true, true, false]],
  #[#[true, true, false, true], #[false, false, true, false], #[false, false, false, true], #[true, false, false, true]],
  #[#[false, true, false, true], #[true, true, true, false], #[false, true, true, true], #[true, false, true, false]],
  #[#[false, false, false, true], #[true, false, false, false], #[false, true, false, false], #[false, false, true, false]],
  #[#[false, false, true, true], #[true, false, true, true], #[true, true, false, false], #[false, true, true, false]],
  #[#[true, false, true, false], #[true, true, true, true], #[true, true, true, false], #[false, true, true, true]],
  #[#[true, true, true, false], #[true, false, false, true], #[true, true, false, true], #[true, true, true, true]],
  #[#[true, true, true, true], #[false, false, false, true], #[true, false, false, true], #[true, true, false, true]],
  #[#[false, true, true, false], #[false, true, false, true], #[true, false, true, true], #[true, true, false, false]],
  #[#[true, false, true, true], #[false, true, true, true], #[true, false, true, false], #[false, true, false, true]],
  #[#[true, true, false, false], #[true, false, true, false], #[false, true, false, true], #[true, false, true, true]]
]
private lemma gf2p4_tri : checkTripartite 4 gf2p4_target = true := by decide +kernel
private lemma gf2p4_tbl_eq : sliceTable 4 gf2p4_target = gf2p4_tbl := by decide +kernel
private lemma gf2p4_inv_ok : checkInvWitness 4 gf2p4_tbl gf2p4_invs = true := by decide +kernel
private lemma gf2p4_res1 : (List.range 30).all (fun n => checkRes1Fail n 12 10) = true := by decide +kernel

theorem gf2p4_beyond_iso_proof (cols : List Nat) (h : HasSameSignature 12 gf2p4_target cols) :
    30 ≤ cols.length := by
  obtain ⟨C, hk, hso, hd⟩ := tripartite_slice_rank_code 4 (by decide) gf2p4_target cols h
    (tripartite_of_checkTripartite 4 (by decide) gf2p4_target gf2p4_tri)
    (nodiv_zmod2_of_invWitness 4 gf2p4_target gf2p4_tbl gf2p4_invs gf2p4_tbl_eq gf2p4_inv_ok)
  simpa [Fintype.card_fin] using code_ge_of_res1Fail C 12 10 30 (by omega) (by omega) hk hso hd gf2p4_res1

private def gf2p5_tbl : List (List (List Bool)) := [
  [[true, false, true, false, true], [true, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [false, false, false, false, true]],
  [[true, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [false, false, false, false, true], [true, false, false, false, false]],
  [[false, false, true, false, true], [true, false, false, true, false], [false, false, false, false, true], [true, false, false, false, false], [false, true, false, false, false]],
  [[true, false, false, true, false], [false, false, false, false, true], [true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false]],
  [[false, false, false, false, true], [true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false], [false, false, false, true, false]]
]
private def gf2p5_invs : Array (Array (Array Bool)) := #[
  #[],
  #[#[true, false, false, true, false], #[false, true, false, false, false], #[true, false, true, true, false], #[false, true, false, true, false], #[false, false, true, false, true]],
  #[#[false, true, false, false, false], #[false, false, true, false, false], #[false, true, false, true, false], #[false, false, true, false, true], #[true, false, false, true, false]],
  #[#[true, false, false, false, true], #[true, true, false, false, true], #[false, true, true, false, false], #[false, false, true, true, false], #[false, false, false, true, true]],
  #[#[false, false, true, false, false], #[false, false, false, true, false], #[false, false, true, false, true], #[true, false, false, true, false], #[false, true, false, false, false]],
  #[#[true, false, false, false, false], #[false, true, false, false, true], #[false, false, true, false, false], #[false, false, false, true, false], #[false, false, false, false, true]],
  #[#[true, true, false, false, true], #[true, true, true, false, true], #[false, false, true, true, false], #[false, false, false, true, true], #[true, false, false, false, true]],
  #[#[true, true, true, false, false], #[false, true, true, true, true], #[false, true, false, true, true], #[true, false, true, false, true], #[true, true, false, true, true]],
  #[#[false, false, false, true, false], #[false, false, false, false, true], #[true, false, false, true, false], #[false, true, false, false, false], #[false, false, true, false, false]],
  #[#[false, true, false, true, false], #[false, false, true, false, true], #[true, true, false, false, false], #[false, true, true, false, true], #[true, false, true, true, false]],
  #[#[false, true, false, false, true], #[true, false, true, false, false], #[false, false, false, true, false], #[false, false, false, false, true], #[true, false, false, false, false]],
  #[#[false, true, true, false, true], #[true, false, true, true, false], #[false, false, true, true, true], #[true, false, false, true, true], #[true, true, false, false, false]],
  #[#[true, true, true, false, true], #[true, true, true, true, true], #[false, false, false, true, true], #[true, false, false, false, true], #[true, true, false, false, true]],
  #[#[false, true, false, true, true], #[true, false, true, false, true], #[true, false, false, false, false], #[false, true, false, false, true], #[true, false, true, false, false]],
  #[#[false, true, true, true, true], #[true, false, true, true, true], #[true, false, true, false, true], #[true, true, false, true, true], #[true, true, true, false, false]],
  #[#[false, true, true, true, false], #[false, false, true, true, true], #[true, true, true, false, true], #[true, true, true, true, true], #[true, true, true, true, false]],
  #[#[false, false, false, false, true], #[true, false, false, false, false], #[false, true, false, false, false], #[false, false, true, false, false], #[false, false, false, true, false]],
  #[#[true, true, false, true, true], #[true, true, true, false, false], #[true, false, true, false, false], #[false, true, false, true, true], #[true, false, true, false, true]],
  #[#[false, false, true, false, true], #[true, false, false, true, false], #[false, true, true, false, true], #[true, false, true, true, false], #[false, true, false, true, false]],
  #[#[false, false, false, true, true], #[true, false, false, false, true], #[true, true, false, true, false], #[false, true, true, false, false], #[false, false, true, true, false]],
  #[#[true, false, true, false, false], #[false, true, false, true, true], #[false, false, false, false, true], #[true, false, false, false, false], #[false, true, false, false, true]],
  #[#[true, true, true, true, false], #[false, true, true, true, false], #[true, true, false, false, true], #[true, true, true, false, true], #[true, true, true, true, true]],
  #[#[true, false, true, true, false], #[false, true, false, true, false], #[true, false, false, true, true], #[true, true, false, false, false], #[false, true, true, false, true]],
  #[#[true, true, false, false, false], #[false, true, true, false, true], #[false, true, true, true, false], #[false, false, true, true, true], #[true, false, false, true, true]],
  #[#[true, true, true, true, true], #[true, true, true, true, false], #[true, false, false, false, true], #[true, true, false, false, true], #[true, true, true, false, true]],
  #[#[true, false, false, true, true], #[true, true, false, false, false], #[true, true, true, true, false], #[false, true, true, true, false], #[false, false, true, true, true]],
  #[#[true, false, true, false, true], #[true, true, false, true, true], #[false, true, false, false, true], #[true, false, true, false, false], #[false, true, false, true, true]],
  #[#[false, false, true, true, false], #[false, false, false, true, true], #[true, false, true, true, true], #[true, true, false, true, false], #[false, true, true, false, false]],
  #[#[true, false, true, true, true], #[true, true, false, true, false], #[true, true, false, true, true], #[true, true, true, false, false], #[false, true, true, true, true]],
  #[#[true, true, false, true, false], #[false, true, true, false, false], #[true, true, true, false, false], #[false, true, true, true, true], #[true, false, true, true, true]],
  #[#[false, false, true, true, true], #[true, false, false, true, true], #[true, true, true, true, true], #[true, true, true, true, false], #[false, true, true, true, false]],
  #[#[false, true, true, false, false], #[false, false, true, true, false], #[false, true, true, true, true], #[true, false, true, true, true], #[true, true, false, true, false]]
]
private lemma gf2p5_tri : checkTripartite 5 gf2p5_target = true := by decide +kernel
private lemma gf2p5_tbl_eq : sliceTable 5 gf2p5_target = gf2p5_tbl := by decide +kernel
private lemma gf2p5_inv_ok : checkInvWitness 5 gf2p5_tbl gf2p5_invs = true := by decide +kernel

theorem gf2p5_beyond_iso_proof (cols : List Nat) (h : HasSameSignature 15 gf2p5_target cols) :
    36 ≤ cols.length := by
  obtain ⟨C, hk, hso, hd⟩ := tripartite_slice_rank_code 5 (by decide) gf2p5_target cols h
    (tripartite_of_checkTripartite 5 (by decide) gf2p5_target gf2p5_tri)
    (nodiv_zmod2_of_invWitness 5 gf2p5_target gf2p5_tbl gf2p5_invs gf2p5_tbl_eq gf2p5_inv_ok)
  simpa [Fintype.card_fin] using gf2p5_code_ge_36 C hk hso hd

private def gf2p6_tbl : List (List (List Bool)) := [
  [[true, true, true, true, true, true], [false, true, true, true, true, true], [false, false, true, true, true, true], [false, false, false, true, true, true], [false, false, false, false, true, true], [false, false, false, false, false, true]],
  [[false, true, true, true, true, true], [false, false, true, true, true, true], [false, false, false, true, true, true], [false, false, false, false, true, true], [false, false, false, false, false, true], [true, false, false, false, false, false]],
  [[false, false, true, true, true, true], [false, false, false, true, true, true], [false, false, false, false, true, true], [false, false, false, false, false, true], [true, false, false, false, false, false], [false, true, false, false, false, false]],
  [[false, false, false, true, true, true], [false, false, false, false, true, true], [false, false, false, false, false, true], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false]],
  [[false, false, false, false, true, true], [false, false, false, false, false, true], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false], [false, false, false, true, false, false]],
  [[false, false, false, false, false, true], [true, false, false, false, false, false], [false, true, false, false, false, false], [false, false, true, false, false, false], [false, false, false, true, false, false], [false, false, false, false, true, false]]
]
private def gf2p6_invs : Array (Array (Array Bool)) := #[
  #[],
  #[#[true, false, false, false, false, false], #[true, true, false, false, false, false], #[false, true, true, false, false, false], #[false, false, true, true, false, false], #[false, false, false, true, true, false], #[false, false, false, false, true, true]],
  #[#[false, true, false, false, false, false], #[false, true, true, false, false, false], #[false, false, true, true, false, false], #[false, false, false, true, true, false], #[false, false, false, false, true, true], #[true, false, false, false, false, false]],
  #[#[true, false, false, false, false, true], #[false, true, false, false, false, false], #[false, false, true, false, false, false], #[false, false, false, true, false, false], #[false, false, false, false, true, false], #[false, false, false, false, false, true]],
  #[#[false, false, true, false, false, false], #[false, false, true, true, false, false], #[false, false, false, true, true, false], #[false, false, false, false, true, true], #[true, false, false, false, false, false], #[false, true, false, false, false, false]],
  #[#[false, true, true, true, true, true], #[true, true, false, false, false, true], #[true, true, true, false, false, true], #[true, true, true, true, false, true], #[true, true, true, true, true, true], #[true, true, true, true, true, false]],
  #[#[true, true, false, false, false, true], #[false, false, true, false, false, false], #[false, false, false, true, false, false], #[false, false, false, false, true, false], #[false, false, false, false, false, true], #[true, false, false, false, false, true]],
  #[#[true, true, true, false, true, false], #[true, false, false, true, true, true], #[true, true, false, false, true, false], #[false, true, true, false, false, true], #[true, false, true, true, false, true], #[true, true, false, true, true, true]],
  #[#[false, false, false, true, false, false], #[false, false, false, true, true, false], #[false, false, false, false, true, true], #[true, false, false, false, false, false], #[false, true, false, false, false, false], #[false, false, true, false, false, false]],
  #[#[false, true, false, true, true, false], #[false, true, true, true, false, true], #[true, false, true, true, true, true], #[true, true, false, true, true, false], #[false, true, true, false, true, true], #[true, false, true, true, false, false]],
  #[#[true, false, true, true, true, false], #[true, true, true, false, false, true], #[true, true, true, true, false, true], #[true, true, true, true, true, true], #[true, true, true, true, true, false], #[false, true, true, true, true, true]],
  #[#[false, true, false, false, true, false], #[false, true, true, false, true, true], #[true, false, true, true, false, false], #[false, true, false, true, true, false], #[false, false, true, false, true, true], #[true, false, false, true, false, false]],
  #[#[true, true, true, false, false, true], #[false, false, false, true, false, false], #[false, false, false, false, true, false], #[false, false, false, false, false, true], #[true, false, false, false, false, true], #[true, true, false, false, false, true]],
  #[#[true, true, true, true, false, false], #[true, false, false, false, true, false], #[false, true, false, false, false, true], #[true, false, true, false, false, true], #[true, true, false, true, false, true], #[true, true, true, false, true, true]],
  #[#[false, true, true, true, false, true], #[true, true, false, false, true, false], #[false, true, true, false, false, true], #[true, false, true, true, false, true], #[true, true, false, true, true, true], #[true, true, true, false, true, false]],
  #[#[true, true, false, true, false, false], #[true, false, true, true, true, false], #[false, true, false, true, true, true], #[true, false, true, false, true, false], #[false, true, false, true, false, true], #[true, false, true, false, true, true]],
  #[#[false, false, false, false, true, false], #[false, false, false, false, true, true], #[true, false, false, false, false, false], #[false, true, false, false, false, false], #[false, false, true, false, false, false], #[false, false, false, true, false, false]],
  #[#[true, false, true, true, false, true], #[false, true, true, false, true, false], #[false, false, true, true, false, true], #[true, false, false, true, true, true], #[true, true, false, false, true, false], #[false, true, true, false, false, true]],
  #[#[false, false, true, false, true, true], #[true, false, true, true, true, true], #[true, true, false, true, true, false], #[false, true, true, false, true, true], #[true, false, true, true, false, false], #[false, true, false, true, true, false]],
  #[#[false, true, false, true, false, true], #[true, true, true, true, true, false], #[false, true, true, true, true, true], #[true, false, true, true, true, false], #[false, true, false, true, true, true], #[true, false, true, false, true, false]],
  #[#[false, true, false, true, true, true], #[true, true, true, true, false, true], #[true, true, true, true, true, true], #[true, true, true, true, true, false], #[false, true, true, true, true, true], #[true, false, true, true, true, false]],
  #[#[false, true, false, false, true, true], #[true, true, true, false, true, true], #[true, true, true, true, false, false], #[false, true, true, true, true, false], #[false, false, true, true, true, true], #[true, false, false, true, true, false]],
  #[#[false, false, true, false, false, true], #[true, false, true, true, false, false], #[false, true, false, true, true, false], #[false, false, true, false, true, true], #[true, false, false, true, false, false], #[false, true, false, false, true, false]],
  #[#[false, true, false, true, false, false], #[false, true, true, true, true, false], #[false, false, true, true, true, true], #[true, false, false, true, true, false], #[false, true, false, false, true, true], #[true, false, true, false, false, false]],
  #[#[true, true, true, true, false, true], #[false, false, false, false, true, false], #[false, false, false, false, false, true], #[true, false, false, false, false, true], #[true, true, false, false, false, true], #[true, true, true, false, false, true]],
  #[#[true, false, true, false, false, true], #[false, true, true, true, false, false], #[false, false, true, true, true, false], #[false, false, false, true, true, true], #[true, false, false, false, true, false], #[false, true, false, false, false, true]],
  #[#[false, true, true, true, true, false], #[false, true, false, false, false, true], #[true, false, true, false, false, true], #[true, true, false, true, false, true], #[true, true, true, false, true, true], #[true, true, true, true, false, false]],
  #[#[true, true, false, false, true, true], #[false, false, true, false, true, true], #[true, false, false, true, false, false], #[false, true, false, false, true, false], #[false, false, true, false, false, true], #[true, false, false, true, false, true]],
  #[#[true, false, true, true, true, true], #[false, true, true, false, false, true], #[true, false, true, true, false, true], #[true, true, false, true, true, true], #[true, true, true, false, true, false], #[false, true, true, true, false, true]],
  #[#[false, false, true, true, true, false], #[false, false, true, false, false, true], #[true, false, false, true, false, true], #[true, true, false, false, true, true], #[true, true, true, false, false, false], #[false, true, true, true, false, false]],
  #[#[false, true, true, false, true, false], #[false, true, false, true, true, true], #[true, false, true, false, true, false], #[false, true, false, true, false, true], #[true, false, true, false, true, true], #[true, true, false, true, false, false]],
  #[#[false, false, false, true, false, true], #[true, false, false, true, true, false], #[false, true, false, false, true, true], #[true, false, true, false, false, false], #[false, true, false, true, false, false], #[false, false, true, false, true, false]],
  #[#[false, false, false, false, false, true], #[true, false, false, false, false, false], #[false, true, false, false, false, false], #[false, false, true, false, false, false], #[false, false, false, true, false, false], #[false, false, false, false, true, false]],
  #[#[false, false, false, false, true, true], #[true, false, false, false, true, true], #[true, true, false, false, false, false], #[false, true, true, false, false, false], #[false, false, true, true, false, false], #[false, false, false, true, true, false]],
  #[#[true, true, false, true, true, true], #[false, false, true, true, false, true], #[true, false, false, true, true, true], #[true, true, false, false, true, false], #[false, true, true, false, false, true], #[true, false, true, true, false, true]],
  #[#[true, true, true, true, true, false], #[true, false, false, false, false, true], #[true, true, false, false, false, true], #[true, true, true, false, false, true], #[true, true, true, true, false, true], #[true, true, true, true, true, true]],
  #[#[true, false, false, true, false, false], #[true, true, false, true, true, false], #[false, true, true, false, true, true], #[true, false, true, true, false, false], #[false, true, false, true, true, false], #[false, false, true, false, true, true]],
  #[#[true, false, true, true, false, false], #[true, true, true, false, true, false], #[false, true, true, true, false, true], #[true, false, true, true, true, true], #[true, true, false, true, true, false], #[false, true, true, false, true, true]],
  #[#[true, false, true, false, true, true], #[false, true, true, true, true, true], #[true, false, true, true, true, false], #[false, true, false, true, true, true], #[true, false, true, false, true, false], #[false, true, false, true, false, true]],
  #[#[true, true, true, false, true, true], #[false, false, false, true, true, true], #[true, false, false, false, true, false], #[false, true, false, false, false, true], #[true, false, true, false, false, true], #[true, true, false, true, false, true]],
  #[#[true, false, true, false, true, false], #[true, true, true, true, true, true], #[true, true, true, true, true, false], #[false, true, true, true, true, true], #[true, false, true, true, true, false], #[false, true, false, true, true, true]],
  #[#[false, true, true, false, false, true], #[true, true, false, true, false, false], #[false, true, true, false, true, false], #[false, false, true, true, false, true], #[true, false, false, true, true, true], #[true, true, false, false, true, false]],
  #[#[true, false, true, false, false, false], #[true, true, true, true, false, false], #[false, true, true, true, true, false], #[false, false, true, true, true, true], #[true, false, false, true, true, false], #[false, true, false, false, true, true]],
  #[#[true, false, false, true, true, false], #[true, true, false, true, false, true], #[true, true, true, false, true, true], #[true, true, true, true, false, false], #[false, true, true, true, true, false], #[false, false, true, true, true, true]],
  #[#[true, false, false, true, false, true], #[false, true, false, true, true, false], #[false, false, true, false, true, true], #[true, false, false, true, false, false], #[false, true, false, false, true, false], #[false, false, true, false, false, true]],
  #[#[false, true, false, false, false, true], #[true, true, true, false, false, false], #[false, true, true, true, false, false], #[false, false, true, true, true, false], #[false, false, false, true, true, true], #[true, false, false, false, true, false]],
  #[#[false, false, true, false, true, false], #[false, false, true, true, true, true], #[true, false, false, true, true, false], #[false, true, false, false, true, true], #[true, false, true, false, false, false], #[false, true, false, true, false, false]],
  #[#[false, true, true, true, false, false], #[false, true, false, false, true, false], #[false, false, true, false, false, true], #[true, false, false, true, false, true], #[true, true, false, false, true, true], #[true, true, true, false, false, false]],
  #[#[true, true, true, true, true, true], #[false, false, false, false, false, true], #[true, false, false, false, false, true], #[true, true, false, false, false, true], #[true, true, true, false, false, true], #[true, true, true, true, false, true]],
  #[#[false, false, false, true, true, false], #[false, false, false, true, false, true], #[true, false, false, false, true, true], #[true, true, false, false, false, false], #[false, true, true, false, false, false], #[false, false, true, true, false, false]],
  #[#[true, true, false, true, false, true], #[false, false, true, true, true, false], #[false, false, false, true, true, true], #[true, false, false, false, true, false], #[false, true, false, false, false, true], #[true, false, true, false, false, true]],
  #[#[false, true, true, false, true, true], #[true, true, false, true, true, true], #[true, true, true, false, true, false], #[false, true, true, true, false, true], #[true, false, true, true, true, true], #[true, true, false, true, true, false]],
  #[#[false, false, true, true, true, true], #[true, false, true, false, false, true], #[true, true, false, true, false, true], #[true, true, true, false, true, true], #[true, true, true, true, false, false], #[false, true, true, true, true, false]],
  #[#[true, true, false, false, true, false], #[true, false, true, false, true, true], #[true, true, false, true, false, false], #[false, true, true, false, true, false], #[false, false, true, true, false, true], #[true, false, false, true, true, true]],
  #[#[true, true, true, false, false, false], #[true, false, false, true, false, false], #[false, true, false, false, true, false], #[false, false, true, false, false, true], #[true, false, false, true, false, true], #[true, true, false, false, true, true]],
  #[#[true, false, false, false, true, false], #[true, true, false, false, true, true], #[true, true, true, false, false, false], #[false, true, true, true, false, false], #[false, false, true, true, true, false], #[false, false, false, true, true, true]],
  #[#[true, true, false, true, true, false], #[true, false, true, true, false, true], #[true, true, false, true, true, true], #[true, true, true, false, true, false], #[false, true, true, true, false, true], #[true, false, true, true, true, true]],
  #[#[false, false, true, true, false, false], #[false, false, true, false, true, false], #[false, false, false, true, false, true], #[true, false, false, false, true, true], #[true, true, false, false, false, false], #[false, true, true, false, false, false]],
  #[#[false, false, false, true, true, true], #[true, false, false, true, false, true], #[true, true, false, false, true, true], #[true, true, true, false, false, false], #[false, true, true, true, false, false], #[false, false, true, true, true, false]],
  #[#[true, false, false, true, true, true], #[false, true, false, true, false, true], #[true, false, true, false, true, true], #[true, true, false, true, false, false], #[false, true, true, false, true, false], #[false, false, true, true, false, true]],
  #[#[false, false, true, true, false, true], #[true, false, true, false, true, false], #[false, true, false, true, false, true], #[true, false, true, false, true, true], #[true, true, false, true, false, false], #[false, true, true, false, true, false]],
  #[#[false, true, true, false, false, false], #[false, true, false, true, false, false], #[false, false, true, false, true, false], #[false, false, false, true, false, true], #[true, false, false, false, true, true], #[true, true, false, false, false, false]],
  #[#[true, false, false, false, true, true], #[false, true, false, false, true, true], #[true, false, true, false, false, false], #[false, true, false, true, false, false], #[false, false, true, false, true, false], #[false, false, false, true, false, true]],
  #[#[true, true, false, false, false, false], #[true, false, true, false, false, false], #[false, true, false, true, false, false], #[false, false, true, false, true, false], #[false, false, false, true, false, true], #[true, false, false, false, true, true]]
]
private lemma gf2p6_tri : checkTripartite 6 gf2p6_target = true := by decide +kernel
private lemma gf2p6_tbl_eq : sliceTable 6 gf2p6_target = gf2p6_tbl := by decide +kernel
private lemma gf2p6_inv_ok : checkInvWitness 6 gf2p6_tbl gf2p6_invs = true := by decide +kernel
private lemma gf2p6_res1 : (List.range 44).all (fun n => checkRes1Fail n 18 14) = true := by decide +kernel

theorem gf2p6_beyond_iso_proof (cols : List Nat) (h : HasSameSignature 18 gf2p6_target cols) :
    44 ≤ cols.length := by
  obtain ⟨C, hk, hso, hd⟩ := tripartite_slice_rank_code 6 (by decide) gf2p6_target cols h
    (tripartite_of_checkTripartite 6 (by decide) gf2p6_target gf2p6_tri)
    (nodiv_zmod2_of_invWitness 6 gf2p6_target gf2p6_tbl gf2p6_invs gf2p6_tbl_eq gf2p6_inv_ok)
  simpa [Fintype.card_fin] using code_ge_of_res1Fail C 18 14 44 (by omega) (by omega) hk hso hd gf2p6_res1

end PdcParametricGF
