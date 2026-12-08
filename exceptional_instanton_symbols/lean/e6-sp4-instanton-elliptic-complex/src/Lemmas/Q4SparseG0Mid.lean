import Lemmas.Q4SparseG0B0Data
namespace E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B0
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def t := z.drop 512
def u := t.drop 192
def v := u.drop 128
def w := v.drop 96
def x := w.drop 64
theorem k0 : (t.take 192).all q = true := by decide +kernel
theorem k1 : (u.take 128).all q = true := by decide +kernel
theorem k2 : (v.take 96).all q = true := by decide +kernel
theorem k3 : (w.take 64).all q = true := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B0
