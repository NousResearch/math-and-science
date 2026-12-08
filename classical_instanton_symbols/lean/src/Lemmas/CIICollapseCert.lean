import Lemmas.CIICollapseTwo
namespace CartanClassicalInstantonSymbols
abbrev C3V := CiiQuad 3
def c3coords := List.finRange 12
def c3quads : List C3V := c3coords.flatMap fun a => (c3coords.filter (a<·)).flatMap fun b => (c3coords.filter (b<·)).flatMap fun c => (c3coords.filter (c<·)).map fun d => (a,b,c,d)
def c3pairs : Array (Fin 12 × Fin 12) := (c3coords.flatMap fun a => (c3coords.filter (a<·)).map fun b => (a,b)).toArray
def c3gen (h : ℕ) : CiiGen 3 := if h<9 then .diag (Fin.ofNat 3 (h/3)) (Fin.ofNat 3 h) else if h<12 then .left (Fin.ofNat 3 h) else .cross 0 1
def c3row (r : ℕ) := let (s,t) := c3pairs[r/13]!; ciiZ4 (q:=3) s t (c3gen (r%13))
private abbrev Sparse := List (ℕ × ℚ)
private def merge (a b : Sparse) : Sparse := match a,b with
  | [],xs | xs,[] => xs
  | x::xs,y::ys => if x.1<y.1 then x::merge xs (y::ys) else if y.1<x.1 then y::merge (x::xs) ys else if x.2+y.2=0 then merge xs ys else (x.1,x.2+y.2)::merge xs ys
 termination_by a.length+b.length
private def scale (c : ℚ) (a : Sparse) := a.map fun x => (x.1,c*x.2)
private abbrev Pivots := Array (Option (Sparse × Sparse))
private def insertPivot (P : Pivots) (r w : Sparse) : ℕ → Pivots
 | 0 => P
 | n+1 => match r with
   | [] => P
   | (i,c)::_ => match P[i]! with
     | none => P.set! i (some (scale c⁻¹ r,scale c⁻¹ w))
     | some (s,z) => insertPivot P (merge r (scale (-c) s)) (merge w (scale (-c) z)) n
private def c3certCompute : Array (List (ℕ × ℤ)) := Id.run do
  let cols := c3quads.toArray
  let mut rows : Array (Sparse × ℕ) := #[]
  for i in [:c3pairs.size*13] do
    let mut r : Sparse := []
    for j in [:cols.size] do
      let a := c3row i cols[j]!
      if a != 0 then r := (j,(a:ℚ)) :: r
    rows := rows.push (r.reverse,i)
  let mut P : Pivots := Array.replicate cols.size none
  for (r,i) in rows.toList.mergeSort (fun a b => a.1.length ≤ b.1.length) do P := insertPivot P r [(i,1)] (cols.size+1)
  let mut out : Array Sparse := Array.replicate cols.size []
  for j in [:cols.size] do
    let i := cols.size-1-j
    let (r,z) := P[i]!.get!
    let mut w := z
    for (t,c) in r.tail do w := merge w (scale (-c) out[t]!)
    out := out.set! i w
  return out.map (fun v => v.map fun x => (x.1,(4*x.2).num))
elab "c3certLiteral" : term => return Lean.toExpr c3certCompute
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
def c3certs : Array (List (ℕ × ℤ)) := c3certLiteral
def c3cert (v : C3V) := c3certs[c3quads.idxOf v]?.getD []
def c3test (a : C3V) := c3quads.all (fun b => ciiLinZ c3row (c3cert a) b == (if b=a then 4 else 0))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem c3test_first : c3test (0,1,2,3) = true := by decide +kernel
end CartanClassicalInstantonSymbols
