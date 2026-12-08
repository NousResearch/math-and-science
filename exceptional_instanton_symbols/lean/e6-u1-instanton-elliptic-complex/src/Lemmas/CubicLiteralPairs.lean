import Lemmas.CubicSparseReplay
namespace E6InstantonComplex.RCSparse
abbrev ZList := List (Nat × Int)
private def fp (a b : Nat) : ZList := Id.run do
  if a < 3 then
    if b < 3 then return if a=b then [(a,2)] else []
    return if a=(b-3)/8 then [] else [(b,1)]
  if b < 3 then return if b=(a-3)/8 then [] else [(a,1)]
  let s := (a-3)/8; let t := (b-3)/8; let x := (a-3)%8; let y := (b-3)%8
  if s=t then return if x=y then [((s+1)%3,2),((s+2)%3,2)] else []
  let (p,q) := if (s+1)%3=t then (y,x) else (x,y)
  let sign : Int := if ([0,106,198,172,30,116,216,178] : List Nat).getD p 0 |>.testBit q then -1 else 1
  return [(3+8*(3-s-t)+(x ^^^ y),sign*(if p=0 then 1 else -1)*(if q=0 then 1 else -1))]
private def fip (r : ZList) (b : Nat) := (r.map (fun p => if p.1=b then p.2 else 0)).sum
private def ds : List (Nat × Nat) := (List.range 24).map (fun i => ((i/8+1)%3,i+3)) ++ (List.range 8).flatMap (fun i => ((List.range 8).filter (i<·)).map (fun j => (3+i,3+j)))
private def fastPair (a b : Nat) : ZList := Id.run do
  let x := a%27; let y := b%27
  let h : Int := if y<3 then 1 else 2
  let mut out : Array (Nat × Int) := #[]
  if a/27=b/27 then
    for ((u,v),i) in ds.zipIdx do
      let term (j k : Nat) := ((fp k x).map (fun p => p.2 * fip (fp j p.1) y)).sum
      let z := h*(term u v - term v u)
      if z != 0 then out := out.push (i,z)
  else
    for i in [:26] do
      let z := h*(if i<2 then fip (fp i x) y - fip (fp 2 x) y else fip (fp (i+1) x) y)
      if z != 0 then out := out.push (52+i,z)
  return out.toList
private def encPair (r : ZList) : Nat := r.foldr (fun (i,z) n => (n <<< 12)+i*32+(z+16).toNat) 0
open Lean
elab "cubePairLit" : term => return toExpr ((List.range 54).map fun a => (List.range 54).foldr (fun b n => (n <<< 48)+(if a<b then encPair (fastPair a b) else 0)) 0)
def pairPages : List Nat := cubePairLit
def litPairAux : Nat → Nat → ZList
  | 0,_ => []
  | n+1,k => if k=0 then [] else ((k%4096)/32,(k%32:Int)-16)::litPairAux n (k/4096)
def litPairN (a b : Nat) := litPairAux 4 (((pairPages.getD a 0) >>> (48*b)) % 2^48)
def litPair (a b : Fin 54) : Row RCLabel := (litPairN a.val b.val).map fun (i,z) => (decodeGen i,z)
set_option maxHeartbeats 60000000
set_option maxRecDepth 8000
theorem literalPairHead : litPair 1 3 = pairRow 1 3 := by decide +kernel
theorem literalPairExact : ∀ a b : Fin 54, a<b → litPair a b = pairRow a b := by intro a; fin_cases a <;> decide +kernel
end E6InstantonComplex.RCSparse
