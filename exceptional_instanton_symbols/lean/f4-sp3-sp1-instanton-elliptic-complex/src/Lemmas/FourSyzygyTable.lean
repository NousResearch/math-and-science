import Lemmas.FourSyzygyAnti
namespace F4Sp3Sp1InstantonComplex.FourSyz
open C3Sparse ZRows
abbrev Dct := Std.TreeMap ℕ QVec
def ratRow (r : R) : QVec := .ofList (r.map (fun p => (p.1,(p.2:ℚ))))
def cubeKer : Array QVec := Id.run do
 let mut piv : Std.TreeMap ℕ (QVec × QVec) := ∅
 let mut acc := #[]
 for (r,i) in inputs.zipIdx do
  let mut x := ratRow r
  let mut y := (∅ : QVec).insert i 1
  for _ in [:piv.size+1] do
   let some (k,v) := x.minEntry? | acc := acc.push y; break
   if let some (w,h) := piv.get? k then
    let c := -(v/w.getD k 1); x := axpyQ x c w; y := axpyQ y c h
   else piv := piv.insert k (x,y); break
 return acc
def lifted (s : QVec) (j : Fin 28) : QVec := .ofList <| s.toList.filterMap fun (k,v) => let (i,g) := rowPair k; if i = j then none else if j < i then some (code j i g,v) else some (code i j g,-v)
def comm (g h : Fin 24) : QVec := ratRow (((pairs g).map (fun ((i,j),v) => (code i j h,v))) ++ ((pairs h).map (fun ((i,j),v) => (code i j g,-v))))
def reduce (p : Dct) (r : QVec) : Dct := Id.run do
 let mut x := r
 for _ in [:p.size+1] do
  let some (k,v) := x.maxEntry? | break
  if let some w := p.get? k then x := axpyQ x (-(v/w.getD k 1)) w else return p.insert k x
 return p
def rels : Dct := Id.run do
 let mut p : Dct := ∅
 for s in cubeKer do
  for j in List.finRange 28 do p := reduce p (lifted s j)
 for g in List.finRange 24 do
  for h in List.finRange 24 do if g < h then p := reduce p (comm g h)
 return p
def serr (r : QVec) : ℕ := Id.run do
 let d := r.foldl (fun (t:ℕ) _ q => t.lcm q.den) 1
 let mut b := 0
 for (k,v) in r.toList do
  let z := v.num*((d/v.den:ℕ):ℤ)
  b := b*2^32+k*65536+z.natAbs*2+(if z<0 then 1 else 0)
 return b
def shortTree (v : Array ℕ) : ℕ → ℕ → ℕ → LUT
| 0,i,_ => .tip (v.getD i 0)
| f+1,i,j => if j ≤ i+1 then .tip (v.getD i 0) else let m := (i+j)/2; match shortTree v f i m,shortTree v f m j with | .tip 0,.tip 0 => .tip 0 | l,r => .fork m l r
open Lean in
elab "syzTable%" : term => do
 let p := rels; let v := (Array.range 9072).map fun i => (p[i]?).elim 0 serr
 return toExpr (shortTree v 15 0 v.size)
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
noncomputable def T : LUT := syzTable%
def unpackR : ℕ → ℕ → R
| 0,_ => []
| n+1,x => if x=0 then [] else let a := x%4294967296; let q : ℤ := a%65536/2; (a/65536, if a%2=0 then q else -q)::unpackR n (x/4294967296)
noncomputable def free := (List.range 9072).filter fun n => T.atN n == 0
#eval (rels.size, (rels.toList.map (fun p => p.2.size)).max?)
theorem free_len : free.length=8036 := by decide +kernel
end F4Sp3Sp1InstantonComplex.FourSyz
