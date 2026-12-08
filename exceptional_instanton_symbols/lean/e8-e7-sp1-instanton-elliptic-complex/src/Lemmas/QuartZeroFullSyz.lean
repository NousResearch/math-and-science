import Lemmas.QuartZeroFullRows
import Lemmas.QuartFullNextDualSort
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def syz : List Row := Id.run do
  let L := ids.toList.map Large.decode
  let t : Std.TreeMap Nat Nat := Std.TreeMap.ofList (L.map (fun (g,a,b) => Q1036.codeID g a b)).zipIdx
  let mut out : List Row := []
  for g in List.finRange 136 do
    for h in List.finRange 136 do
      if g<h && MP.ag g + MP.ag h == w then
        let a := (MP.ap h).filterMap fun (i,j,v) => (t[Q1036.codeID g i j]?).map fun k => (k,v)
        let b := (MP.ap g).filterMap fun (i,j,v) => (t[Q1036.codeID h i j]?).map fun k => (k,-v)
        out := (a++b)::out
  for m in List.range 112 do
    for i in List.range 112 do
      if MP.ag 133 + MP.aw m + MP.aw i == w then
        let a := (CubStruct.data (m/14))[m%14]?.getD []
        let q : List (ℤ × G × Nat) := (2,133,m)::a.map (fun (z : Nat) => (((z%16 : Nat):ℤ)-8,Fin.ofNat 136 (z/1792),z/16%112))
        let b := q.filterMap fun (v,g,j) => (t[Q1036.codeID g (min i j) (max i j)]?).map (fun k => (k,if i<j then v else -v))
        out := b::out
  return out
def sp : Array Nat := eval% (syz.map Chunks.encRow).toArray
def S := sp.toList.map (Chunks.unRow 128)
def isNull (i : Nat) := (acc (Chunks.unRow 128 sp[i]!)).isEmpty
#eval (sp.size,syz.map List.length |>.sum,rank? 512 (Dual.sortRows S))
#eval (List.range sp.size).all isNull
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
