import Lemmas.Q4SparseG0B4Data
namespace E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B4
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def t := z.drop 512
def u := t.drop 96
def v := u.drop 64
def w := v.drop 48
theorem k0 : (t.take 96).all q = true := by decide +kernel
theorem k1 : (u.take 64).all q = true := by decide +kernel
theorem k2 : (v.take 48).all q = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B4
