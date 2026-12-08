import Lemmas.Quart668DataB
import Lemmas.QuartDepCompressed
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
open Sparse Dep Chunks Radix
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def keys : Array Nat := (RR.flatten.map Prod.fst).eraseDups.toArray
def packKeys (a : Array Nat) := ((List.range ((a.size+15)/16)).map (fun i => (List.range 16).foldr (fun j z => (z<<<28)+a[16*i+j]?.getD 0) 0)).toArray
def ks := eval% packKeys keys
def key (i : Nat) := (ks[i/16]?.getD 0 >>> (28*(i%16)))%268435456
def ren := eval% (RR.map (rekey (fun n => keys.toList.idxOf n))).map encRow
def short := ren.map (unRow 64)
lemma restore : short.map (rekey key) = RR := by apply beq_iff_eq.mp; decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
