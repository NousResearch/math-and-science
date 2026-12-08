import Lemmas.HighestMiddleSound
import Lemmas.HighestLowCache
namespace E6InstantonComplex.HB.Mid
abbrev RR := List (Nat × Rat)
abbrev Pivot := RR × RR
def inc (r:RR) (p:Nat × Rat) : RR := let v := p.2 + (r.lookup p.1).getD 0; let s := r.filter (fun q => q.1 != p.1); if v=0 then s else (p.1,v)::s
def sax (r:RR) (a:Rat) (s:RR) : RR := s.foldl (fun w p => inc w (p.1,a*p.2)) r
def scaleR (r:RR) (a:Rat) : RR := r.map (fun p => (p.1,p.2*a))
def work (base : Array Pivot) (r w:RR) : Nat → Option (Nat × Pivot) × RR
 | 0 => (none,[])
 | n+1 => match r with
   | [] => (none,w)
   | p::ps => let (k,v) := ps.foldl (fun a b => if a.1<b.1 then a else b) p; let (q,s):=base[k]!; if q.isEmpty then (some (k,scaleR r (1/v),scaleR w (1/v)),[]) else work base (sax r (-v) q) (sax w (-v) s) n
abbrev TagRow := Nat × RR
def wg (i:Nat) : Int := if i=0 then 2 else if i<11 then 0 else if i<27 then 1 else if i=27 then -2 else if i<38 then 0 else -1
def pr (a b : Nat) : ZList := if a<27 && b≥27 then (Low.literal (Fin.ofNat 27 a) (Fin.ofNat 27 (b-27))).map fun p => (gen p.1,p.2) else []
def entries (j:Nat) : List TagRow := Id.run do
 let mut rs := #[]
 for a in [:54] do
  for b in [a+1:54] do
   for c in [b+1:54] do
    if wg a+wg b+wg c = (j:Int)-1 then
     let term (x y z:Nat) (sg:Int) := (pr y z).map (fun p => (79*x+p.1,(sg*p.2:Rat)))
     let r := term a b c 1 ++ term b a c (-1) ++ term c a b 1
     if !r.isEmpty then rs := rs.push ((a*54+b)*54+c,r)
 return rs.toList

def witnessPage (j:Nat) : Array Nat := Id.run do
 let rs:=entries j
 let mut piv : Array Pivot := Array.replicate 4266 ([],[])
 let mut pg : Array Nat := Array.replicate 54 0
 let keep := (rs.filter (fun p => 2916≤p.1)).mergeSort (fun a b => a.2.length ≤ b.2.length)
 let head := rs.filter (fun p => p.1<2916)
 for (k,r) in keep ++ head do
  let (newp,rel) := work piv r [(k,1)] 128
  if let some (i,b) := newp then piv := piv.set! i b
  if k<2916 then
   let v : RR := if newp.isSome then [(k,2)] else scaleR (rel.filter (fun p => p.1 != k)) (-2)
   let packed := v.foldr (fun p n => (n <<< 24)+p.1*32+(p.2.num+16).toNat) 0
   pg := pg.set! (k/54) (pg[k/54]! + (packed <<< (384*(k%54))))
 return pg
open Lean in
elab "hbMiddlePages" : term => return toExpr ((witnessPage 2).toList,(witnessPage 3).toList)
def sheets : List Nat × List Nat := hbMiddlePages
def unpackW : Nat → Nat → ZList | 0,_ => [] | n+1,k => if k=0 then [] else (k%16777216/32,(k%32:Int)-16)::unpackW n (k/16777216)
def W (j t : Nat) : ZList := unpackW 16 ((((if j=2 then sheets.1 else sheets.2).getD (t/54) 0) >>> (384*(t%54))) % (2^384))
theorem replay_head : checkW 2 twoT 100 (W 2 100) = true := by decide +kernel
end E6InstantonComplex.HB.Mid
