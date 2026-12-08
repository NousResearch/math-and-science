import Lemmas.Q4Deleted10Front
import Lemmas.Q4Deleted10Mid
import Lemmas.Q4Deleted10MidB
import Lemmas.Q4Deleted10TailA
import Lemmas.Q4Deleted10TailB
import Lemmas.Q4Deleted10TailC
import Lemmas.Q4Deleted10TailE
import Lemmas.Q4Deleted10TailF
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B10
set_option maxRecDepth 10000
set_option Elab.async false
attribute [local irreducible] u v q z d rs xs lastRows
private theorem hlast : lastRows.all q = true := t0 (t1 tailDone)
private theorem h400 : (v.drop 400).all q = true := by rw [lastRowsEq]; exact hlast
private theorem allv : v.all q = true := m0 (m1 (m2 (m3a (m4a (m4b (m4c h400))))))
private theorem hz : z.all q = true := front allv
private theorem hc : rs.zipIdx.all (chk d) = true := (congrArg (fun f => rs.zipIdx.all f) (Fast.check_eq d)).symm.trans (by have h := hz; unfold z q at h; exact h)
theorem _root_.E6Sp4InstantonComplex.Q4Replay.deleted10 : deletedOK 10 := laneClose 10 xs rs d hxs hrs hc hn
end E6Sp4InstantonComplex.Q4Replay.Lane.B10
