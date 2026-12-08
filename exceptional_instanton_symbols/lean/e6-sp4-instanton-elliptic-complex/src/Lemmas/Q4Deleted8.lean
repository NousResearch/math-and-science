import Lemmas.Q4Deleted8TailA
import Lemmas.Q4Deleted8TailB
import Lemmas.Q4Deleted8TailC
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B8
set_option maxRecDepth 10000
set_option Elab.async false
attribute [local irreducible] u v q z d rs xs
private theorem allv : v.all q = true := m0 (m1 (m2 (t0 (t1 (t2 (t3 tailDone))))))
private theorem hz : z.all q = true := front allv
private theorem hc : rs.zipIdx.all (chk d) = true := (congrArg (fun f => rs.zipIdx.all f) (Fast.check_eq d)).symm.trans (by have h := hz; unfold z q at h; exact h)
theorem _root_.E6Sp4InstantonComplex.Q4Replay.deleted8 : deletedOK 8 := laneClose 8 xs rs d hxs hrs hc hn
end E6Sp4InstantonComplex.Q4Replay.Lane.B8
