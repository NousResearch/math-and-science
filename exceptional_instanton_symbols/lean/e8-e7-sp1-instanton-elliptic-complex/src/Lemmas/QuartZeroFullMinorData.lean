import Lemmas.QuartZeroFullMod
import Lemmas.QuartZeroFullRows
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def propQ (p : Nat) (rs : List Row) := Id.run do
  let mut t : Std.TreeMap Nat (Bits × Bits) := ∅
  let mut use := #[]
  for (r,i) in rs.zipIdx do
    let mut x := image (fun k => (1 <<< (k%p),0)) r
    let mut a : Bits := (1 <<< t.size,0)
    for _ in [:p+1] do
      let y := x.1 ||| x.2
      if y == 0 then break
      let k := y.log2
      let neg := x.2.testBit k
      match t[k]? with
      | none => t := t.insert k (if neg then (x.swap,a.swap) else (x,a)); use := use.push i; break
      | some (u,b) => x := addB x (if neg then u else u.swap); a := addB a (if neg then b else b.swap)
  let mut q : Array Bits := Array.replicate p (0,0)
  for (k,(x,a)) in t.toList do
    let mut y := (x.1 ||| x.2) ^^^ (1 <<< k); let mut v := a
    for _ in [:p] do
      if y == 0 then break
      let j := y.log2; y := y ^^^ (1 <<< j); let b := q[j]!
      v := addB v (if x.2.testBit j then b else b.swap)
    q := q.set! k v
  return (use,q)
def p : Nat := 2053
def pk (n : Nat) (f : Nat → Nat) := (List.range n).foldr (fun i z => (z<<<1820) + f i) 0
def packQ (q : Array Bits) (f : Bits → Nat) := ((List.range ((p+31)/32)).map (fun i => pk 32 (fun j => f (q[32*i+j]?.getD (0,0))))).toArray
def nids : Array Nat := eval% (propQ p R).1.map fun i => ids[i]!
def qp : Array Nat := eval% packQ (propQ p R).2 Prod.fst
def qm : Array Nat := eval% packQ (propQ p R).2 Prod.snd
def func (k : Nat) : Bits := (Large.func qp 1820 p k,Large.func qm 1820 p k)
def run (i : Nat) := let c := nids[i]!; Large.testID false w (Large.decode c) && image func (idRow c) == (1<<<i,0)
#eval nids.size
#eval (List.range 1820).all run
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
