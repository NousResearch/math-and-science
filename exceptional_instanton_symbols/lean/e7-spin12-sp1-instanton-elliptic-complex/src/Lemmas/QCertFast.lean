import Lemmas.QCertElim
namespace E7Spin12Sp1InstantonComplex
private def qFastRow (d : Bool) (x : QcRaw) : QcRow := (((qcCand x).dedup.map (fun t => (t,qcEntry d x t))).filter (fun p => decide (p.2 ≠ 0))).insertionSort (fun a b => qcCode a.1 ≤ qcCode b.1)
private lemma qFastVec (d : Bool) (x : QcRaw) : qcVec (qFastRow d x) = qcVec (qcRow d x) := by
  have h : (qFastRow d x).Perm (qcRow d x) := (List.perm_insertionSort ..).trans (List.mergeSort_perm ..).symm
  ext t; apply congrArg Int.cast
  have hs (r : QcRow) : qcVal r t = (r.map (fun p => if p.1=t then p.2 else 0)).sum := by induction r with | nil => rfl | cons p r ih => simp [qcVal,ih]
  simp only [hs]; exact (h.map _).sum_eq

def qcFastRows (d : Bool) (w : Weight) := (qcSources w).map (qFastRow d)
theorem qc_fast_block (d : Bool) (w : Weight) (f n : ℕ) (h : qcRank? f (qcFastRows d w) = some n) : Module.finrank ℂ (qBlock d w) = n := by
  have he : qcSpace (qcFastRows d w) = qcSpace (qcRows d w) := by unfold qcSpace; congr 1; ext v; simp [qcFastRows,qcRows,qFastVec]
  rw [qc_block_rows,← he]; exact qc_rank_sound _ _ _ h
set_option maxHeartbeats 2000000 in
theorem qc_deleted_one : Module.finrank ℂ (qBlock true (repWt true [0,0,2,2,4,4,0])) = 1 := by
  apply qc_fast_block (f:=16); decide +kernel
end E7Spin12Sp1InstantonComplex
