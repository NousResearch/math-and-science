import Lemmas.QuartFullNext327DataB
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Next327B
open Dep
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
private lemma checkC : C.all (fun r => testFast RR r.head!.1 r) = true := by decide +kernel
private lemma lengthR : RR.length ≤ 340 := by decide +kernel
private lemma rev_space (rs : List Sparse.Row) : Sparse.space rs = Sparse.space rs.reverse := by simp [Sparse.space]
theorem fullRank : Module.finrank ℂ (Sparse.space (quartBlock false 11558172635528)) = 327 := by
  apply Nat.le_antisymm _ Lower327.lowerBoth.2
  rw [blockEq, MP.same, src, rev_space R, mat, ← num]
  exact upperFast lengthR (List.all_eq_true.mp checkC)
end E8E7Sp1InstantonComplex.Replay.QuartNum.Next327B
