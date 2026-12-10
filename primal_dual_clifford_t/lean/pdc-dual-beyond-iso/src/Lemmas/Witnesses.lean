import Lemmas.Defs
import Lemmas.BeyondIsotropy

private def gf2p4_tbl : List (List (List Bool)) :=
  [[[true, true, true, true], [false, true, true, true], [false, false, true, true], [false, false, false, true]],
   [[false, true, true, true], [false, false, true, true], [false, false, false, true], [true, false, false, false]],
   [[false, false, true, true], [false, false, false, true], [true, false, false, false], [false, true, false, false]],
   [[false, false, false, true], [true, false, false, false], [false, true, false, false], [false, false, true, false]]]

private def gf2p5_tbl : List (List (List Bool)) :=
  [[[true, false, true, false, true], [true, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [false, false, false, false, true]],
   [[true, true, false, true, false], [false, false, true, false, true], [true, false, false, true, false], [false, false, false, false, true], [true, false, false, false, false]],
   [[false, false, true, false, true], [true, false, false, true, false], [false, false, false, false, true], [true, false, false, false, false], [false, true, false, false, false]],
   [[true, false, false, true, false], [false, false, false, false, true], [true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false]],
   [[false, false, false, false, true], [true, false, false, false, false], [false, true, false, false, false], [false, false, true, false, false], [false, false, false, true, false]]]

private theorem gf2p4_tri_ok : checkTripartite 4 gf2p4_target = true := by decide +kernel
private theorem gf2p4_tbl_ok : sliceTable 4 gf2p4_target = gf2p4_tbl := by decide +kernel
private theorem gf2p4_nodiv_ok : checkNoDivTbl 4 gf2p4_tbl = true := by decide +kernel

private theorem gf2p5_tri_ok : checkTripartite 5 gf2p5_target = true := by decide +kernel
private theorem gf2p5_tbl_ok : sliceTable 5 gf2p5_target = gf2p5_tbl := by decide +kernel
private theorem gf2p5_nodiv_ok : checkNoDivTbl 5 gf2p5_tbl = true := by decide +kernel

theorem gf2p4_beyond_isotropy_proof (cols : List Nat) (h : HasSameSignature 12 gf2p4_target cols) : 30 ≤ cols.length :=
  gf2p4_beyond_isotropy_of_checks gf2p4_target cols gf2p4_tbl h gf2p4_tri_ok gf2p4_tbl_ok gf2p4_nodiv_ok

theorem gf2p5_beyond_isotropy_proof (cols : List Nat) (h : HasSameSignature 15 gf2p5_target cols) : 36 ≤ cols.length :=
  gf2p5_beyond_isotropy_of_checks gf2p5_target cols gf2p5_tbl h gf2p5_tri_ok gf2p5_tbl_ok gf2p5_nodiv_ok
