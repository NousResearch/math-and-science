import Lemmas.QcDropMinor
namespace E7Su8InstantonComplex.QcPacked.Drop
open LowRankCert
/- Greedy Markowitz pivot choices are untrusted: the kernel only checks the rank of the resulting sparse minor. -/
abbrev Mat := List (ℕ × Row)
private def mark (rs : Mat) : Option (ℕ × ℕ) := Id.run do
  let freq := rs.foldl (fun (t : Std.TreeMap ℕ Nat) (_,r) => r.foldl (fun t (j,_) => t.insert j ((t[j]?.getD 0)+1)) t) ∅
  let mut best := 10000000; let mut res := none
  for (i,r) in rs do
    let n := r.length - 1
    for (j,_) in r do
      let a := (freq[j]! - 1)*n
      if a < best then best := a; res := some (i,j)
  return res
private def elim (r : Row) (col : ℕ) (u : ℤ) (x : Row) : Row := match x.lookup col with
| none => x
| some v => let g : ℤ := Int.gcd u v; addS (-(v/g)) r (addS (u/g) x [])
private def picks : ℕ → Mat → List (ℕ × ℕ)
| 0,_ => []
| n+1,m => match mark m with
  | none => []
  | some (i,j) => let r := (m.lookup i).get!; let u := (r.lookup j).get!; (i,j)::picks n ((m.filter (fun x => x.1 != i)).map (fun x => (x.1,elim r j u x.2)))
def plan (m : List Row) := picks m.length ((m.map (fun r => addS 1 r [])).zipIdx.map Prod.swap)
theorem planned_le (m : List Row) : Module.finrank ℂ (space (minor m (plan m))) ≤ Module.finrank ℂ (space m) := minor_le _ _
end E7Su8InstantonComplex.QcPacked.Drop
