import Lemmas.QuartTernaryMinor
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Ternary
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def fastPlus (a b : V3) : V3 :=
  let az := a.1 ||| a.2; let bz := b.1 ||| b.2
  (rm a.1 bz ||| rm b.1 az ||| (a.2 &&& b.2), rm a.2 bz ||| rm b.2 az ||| (a.1 &&& b.1))
def build (d : Bool) (w p n : Nat) : Nat × Array Nat := Id.run do
  let rs := MP.rows d w; let ids := (MP.aids d w).toArray
  let mut t : Std.TreeMap Nat (V3 × V3) := ∅
  let mut used := #[]
  for (r,i) in rs.zipIdx do
    let mut x := image (fun k => (1 <<< (k%p),0)) r; let mut a : V3 := (1 <<< t.size,0)
    for _ in [:p+1] do
      let z := x.1 ||| x.2
      if z == 0 then break
      let k := z.log2; let neg := x.2.testBit k
      match t[k]? with
      | none => t := t.insert k (if neg then (x.swap,a.swap) else (x,a)); used := used.push (Large.idCode ids[i]!); break
      | some (v,b) => x := fastPlus x (if neg then v else v.swap); a := fastPlus a (if neg then b else b.swap)
  let mut q : Array V3 := Array.replicate p (0,0)
  for (k,(x,a)) in t.toList do
    let mut y := (x.1 ||| x.2) ^^^ (1 <<< k); let mut v := a
    for _ in [:p] do
      if y == 0 then break
      let j := y.log2; y := y ^^^ (1 <<< j)
      let b := q[j]!; v := fastPlus v (if x.2.testBit j then b else b.swap)
    q := q.set! k v
  let packed := ((List.range ((p+31)/32)).map (fun i => (List.range 32).foldr (fun j z => let a := q[32*i+j]?.getD (0,0); (z<<<(2*n))+(a.2<<<n)+a.1) 0)).toArray
  return (used.toList.foldr (fun i z => (z<<<22)+i) 0, packed)
def func (q : Array Nat) (n p k : Nat) : V3 :=
  let j := k%p; let x := q[j/32]?.getD 0 >>> (2*n*(j%32)); (x%(2^n),(x>>>n)%(2^n))
end E8E7Sp1InstantonComplex.Replay.QuartNum.Ternary
