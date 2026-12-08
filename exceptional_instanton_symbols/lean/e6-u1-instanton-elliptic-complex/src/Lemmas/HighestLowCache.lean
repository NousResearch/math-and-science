import Lemmas.HighestLowWitness
namespace E6InstantonComplex.HB.Low
private abbrev NZ := List (Nat × Int)
private def prodFast (a b : Nat) : NZ := Id.run do
 if a<3 then
  if b<3 then return if a=b then [(a,2)] else []
  return if a=(b-3)/8 then [] else [(b,1)]
 if b<3 then return if b=(a-3)/8 then [] else [(a,1)]
 let s := (a-3)/8; let t := (b-3)/8; let x := (a-3)%8; let y := (b-3)%8
 if s=t then return if x=y then [((s+1)%3,2),((s+2)%3,2)] else []
 let (p,q) := if (s+1)%3=t then (y,x) else (x,y)
 let sg : Int := if ([0,106,198,172,30,116,216,178] : List Nat).getD p 0 |>.testBit q then -1 else 1
 return [(3+8*(3-s-t)+(x ^^^ y),sg*(if p=0 then 1 else -1)*(if q=0 then 1 else -1))]
private def atY (r:NZ) (y:Nat) := (r.map (fun p => if p.1=y then p.2 else 0)).sum
private def ds : List (Nat × Nat) := (List.range 24).map (fun i => ((i/8+1)%3,i+3)) ++ (List.range 8).flatMap (fun i => ((List.range 8).filter (i<·)).map (fun j => (3+i,3+j)))
private def fast (x y : Nat) : NZ := Id.run do
 let mut out : Array (Nat × Int) := #[]
 let h : Int := if y<3 then 1 else 2
 for ((u,v),i) in ds.zipIdx do
  let term (j k : Nat) := ((prodFast k x).map (fun p => p.2 * atY (prodFast j p.1) y)).sum
  let z := h*(term u v-term v u)
  if z != 0 then out := out.push (i,z)
 for i in [:27] do
  let z := h*atY (prodFast i x) y
  if z != 0 then out := out.push (52+i,z)
 return out.toList
private def pack (r : NZ) : Nat := r.foldr (fun p n => (n <<< 12) + p.1*32 + (p.2+16).toNat) 0
open Lean in
elab "hbLowPageCache" : term => return toExpr ((List.range 27).map fun a => ((List.range 27).foldr (fun b page => (page <<< 48)+pack (fast a b)) 0))
def pages : List Nat := hbLowPageCache
def ungen (k : Nat) : TFLabel := if h : k<52 then .inl ⟨k,h⟩ else .inr (Fin.ofNat 27 (k-52))
def unpack : Nat → Nat → ZList
 | 0,_ => []
 | n+1,k => if k=0 then [] else (ungen ((k%4096)/32),(k%32:ℤ)-16)::unpack n (k/4096)
def literal (a b : J) := unpack 4 (((pages.getD a.val 0) >>> (48*b.val)) % 2^48)
set_option maxHeartbeats 60000000
set_option maxRecDepth 8000
theorem literal_first : ∀ b : J, literal 0 b = cached 0 b := by decide +kernel
end E6InstantonComplex.HB.Low
