import Lemmas.QuartZeroFullSyz
import Lemmas.QuartZeroFullTrie
import Lemmas.QuartDepCompressed
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Pack
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def cu (i : Nat) := (ids[i]?.getD 0)
def mcode (c : Nat) := let (g,a,b) := Large.decode c; Large.idCode (g,a,b)
def idpk (j : Nat) := (List.range 128).foldr (fun i z => (z<<<22)+cu (128*j+i)) 0
def iseg : Array Nat := eval% ((List.range 16).map idpk).toArray
def id (i : Nat) := ((iseg[i/128]?.getD 0) >>> (22*(i%128))) % 4194304
def canon (i : Nat) := idRow (id i)
def idsOK (i : Nat) := ids[i]?.getD 0 == id i
#eval (List.range 2016).all idsOK
set_option trace.profiler true in
set_option trace.profiler.threshold 1 in
example : (List.range' 1830 32).all idsOK = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Pack
