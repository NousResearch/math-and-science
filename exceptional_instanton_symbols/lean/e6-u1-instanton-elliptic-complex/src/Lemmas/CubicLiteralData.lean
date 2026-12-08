import Lemmas.CubicLiteralPairs
namespace E6InstantonComplex.RCSparse
private def mkRecords : Unit → Array Nat := fun _ => Id.run do
  let P := (Array.range 54).map fun a => (Array.range 54).map fun b => litPairN a b
  let raw (a b c : Nat) :=
    let tm (x y z : Nat) (s : Int) := ((P[y]!)[z]!).map fun p => (54*p.1+x,s*p.2)
    tm a b c 1 ++ tm b a c (-1) ++ tm c a b 1
  let mut rs : Array URaw := #[]
  for a in [:54] do
    for b in [a+1:54] do
      for c in [b+1:54] do
        let u := ((raw a b c).map fun (i,z) => (i,(z%3).toNat)).filter fun p => p.2 != 0
        if !u.isEmpty then rs := rs.push ((a*54+b)*54+c,u.mergeSort (fun p q => p.1 ≤ q.1))
  let mut w := (rs.toList.mergeSort (fun p q => p.2.length ≤ q.2.length)).foldl uinsert (Array.replicate 4212 (0,[],[]))
  let mut ret := Array.replicate 4212 0
  for idx in [:4212] do
    let p := 4211-idx; let (t,r,k) := w[p]!
    let mut comb := k
    for (q,b) in r.drop 1 do comb := uadd comb (uscale (3-b) w[q]!.2.2)
    w := w.set! p (t,r,comb)
    let rw := (raw (t/2916) (t/54%54) (t%54)).foldr (fun (i,z) n => n*262144+i*32+(z+16).toNat) 0
    let inv := comb.foldr (fun (i,b) n => n*16384+2*i+b) 0
    ret := ret.set! p (t+2^18*rw+2^72*inv)
  return ret
open Lean
elab "quoteCubicPages" : term => do
  let a := mkRecords ()
  return toExpr ((List.range 132).map fun k => (List.range 32).foldr (fun j n => (n <<< 384) + a.getD (32*k+j) 0) 0)
def dataPages : List Nat := quoteCubicPages
def recN (u : Nat) := (dataPages.getD (u/32) 0 >>> (u%32*384)) % 2^384
def selN (u : Nat) := decodeT (recN u % 2^18)
def rawN (u : Nat) := unpackRaw 3 ((recN u >>> 18) % 2^54)
private def wtAux : Nat → Nat → Row Nat
  | 0,_ => []
  | n+1,k => if k=0 then [] else let d := k%16384-1; (d/2,Int.ofNat (d%2+1))::wtAux n (k/16384)
def wtN (u : Nat) := wtAux 22 (recN u >>> 72)
set_option maxHeartbeats 60000000
set_option maxRecDepth 8000
theorem literalDataHead : rawN 0 = triple litPair (selN 0) ∧ unitCheck (decodeCol 0) (bindRow (wtN 0) rawN) = true := by decide +kernel
#eval dataPages.length
#eval (wtN 4211).length
end E6InstantonComplex.RCSparse
