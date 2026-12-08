import Lemmas.QuartZeroFullMinorData
import Lemmas.QuartZeroFullSyz
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def ssel : Array Nat := eval% (propQ 277 S).1
def spq : Array Bits := eval% (propQ 277 S).2
def stest (i : Nat) := let j := ssel[i]!; (j < sp.size) && image (fun k => spq[k%277]!) (Chunks.unRow 128 sp[j]!) == (1<<<i,0)
#eval (ssel.size, (List.range 196).all stest)
set_option trace.profiler true in
set_option trace.profiler.threshold 1 in
example : (List.range 16).all stest = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
