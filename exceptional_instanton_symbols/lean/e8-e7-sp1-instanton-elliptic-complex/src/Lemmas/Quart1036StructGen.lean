import Lemmas.Quart1036Rows
import Lemmas.CubStructRecipe
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
abbrev ID := G × Nat × Nat
def codeID (g : G) (a b : Nat) := (g.val * 112 + a) * 112 + b
def syz (L : List ID) : List Row := Id.run do
  let w := 11420733682060
  let t : Std.TreeMap Nat Nat := Std.TreeMap.ofList (L.map (fun (g,a,b) => codeID g a b)).zipIdx
  let mut out : List Row := []
  for g in List.finRange 136 do
    for h in List.finRange 136 do
      if g<h && MP.ag g + MP.ag h == w then
        let a := (MP.ap h).filterMap fun (i,j,v) => (t[codeID g i j]?).map fun k => (k,v)
        let b := (MP.ap g).filterMap fun (i,j,v) => (t[codeID h i j]?).map fun k => (k,-v)
        out := (a++b)::out
  for m in List.range 112 do
    for i in List.range 112 do
      if MP.ag 133 + MP.aw m + MP.aw i == w then
        let a := (CubStruct.data (m/14))[m%14]?.getD []
        let q : List (ℤ × G × Nat) := (2,133,m)::a.map (fun (z : Nat) => (((z%16 : Nat):ℤ)-8,Fin.ofNat 136 (z/1792),z/16%112))
        let b := q.filterMap fun (v,g,j) => (t[codeID g (min i j) (max i j)]?).map (fun k => (k,if i<j then v else -v))
        out := b::out
  return out
def orient (L : List ID) : List Row := let swap (p : Nat × ℤ) := (1035-p.1,p.2); let s := (syz L).map (List.map swap); ((build 256 ∅ s).get!).values.map (List.map swap)
def packed : List Nat := eval% (orient qi).map Chunks.encRow
def certs := packed.map (Chunks.unRow 1024)
lemma count63 : certs.length = 63 := by decide +kernel
lemma retained : (Dep.keep certs 1036).length = 973 := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
