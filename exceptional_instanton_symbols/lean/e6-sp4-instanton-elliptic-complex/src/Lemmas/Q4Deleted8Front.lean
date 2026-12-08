import Lemmas.Q4DeletedLane8Data
import Lemmas.Q4Deleted30CheckFast
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B8
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def z := rs.zipIdx
def q := Fast.check d
def u := z.drop 256
def v := u.drop 256
private theorem h0 : (z.take 256).all q = true := by decide +kernel
private theorem h1 : (u.take 256).all q = true := by decide +kernel
attribute [local irreducible] z q v u rs d
theorem front (h : v.all q = true) : z.all q = true := by unfold v u at h; exact splitAll (xs := z) (f := q) 256 h0 (splitAll (xs := z.drop 256) (f := q) 256 (by simpa only [u] using h1) h)
end E6Sp4InstantonComplex.Q4Replay.Lane.B8
