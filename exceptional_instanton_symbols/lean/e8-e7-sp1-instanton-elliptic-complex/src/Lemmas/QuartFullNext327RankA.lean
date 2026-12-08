import Lemmas.QuartFullNextFast
import Lemmas.QuartFullNext327DataA
import Lemmas.QuartFullNextLower
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Next327A
open Chunks Dep
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
private def ds : List Nat := eval% (ker RR.reverse).map encRow
private def C := ds.map (unRow 512)
private lemma checkC : C.all (fun r => testFast RR.reverse r.head!.1 r) = true := by decide +kernel
private lemma lengthC : (keep C 340).length = 327 := by decide +kernel
private lemma lengthR : RR.reverse.length ≤ 340 := by decide +kernel
private lemma rev_space (rs : List Sparse.Row) : Sparse.space rs = Sparse.space rs.reverse := by simp [Sparse.space]
theorem fullRank : Module.finrank ℂ (Sparse.space (quartBlock false 11491669780810)) = 327 := by
  apply Nat.le_antisymm _ Lower327.lowerBoth.1
  rw [blockEq, MP.same, src, mat, rev_space RR, ← lengthC]
  exact upperFast lengthR (List.all_eq_true.mp checkC)
end E8E7Sp1InstantonComplex.Replay.QuartNum.Next327A
