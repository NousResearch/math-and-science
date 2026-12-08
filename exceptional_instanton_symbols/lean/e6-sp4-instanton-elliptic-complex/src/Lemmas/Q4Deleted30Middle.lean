import Lemmas.Q4Deleted30Prefix
import Lemmas.Q4Deleted30CheckFast
namespace E6Sp4InstantonComplex.Q4Replay.G3Thirty
open Lane
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def qf := Fast.check d
def b1 := b.drop 64
def b2 := b1.drop 64
def b3 := b2.drop 64
def b4 := b3.drop 64
private theorem k0 : (b.take 64).all qf = true := by decide +kernel
private theorem k1 : (b1.take 64).all qf = true := by decide +kernel
private theorem k2 : (b2.take 64).all qf = true := by decide +kernel
private theorem k3 : (b3.take 64).all qf = true := by decide +kernel
attribute [local irreducible] qf b
theorem middle (h : b4.all qf = true) : b.all qf = true := splitAll 64 k0 (splitAll 64 k1 (splitAll 64 k2 (splitAll 64 k3 h)))
end E6Sp4InstantonComplex.Q4Replay.G3Thirty
