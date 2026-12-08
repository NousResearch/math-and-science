import Lemmas.FourSyzygyAnti
import Lemmas.RelQuarticFiltered
namespace F4Sp3Sp1InstantonComplex.RelQ
open C3Sparse
abbrev ZL := List (ℕ × ℤ)
def hits (k d : ℕ) : Bool := k/32768 == d || k/1024%32 == d || k/32%32 == d || k%32 == d
def order (k : ℕ) := ((if hits k 21 then 1 else 0)+(if hits k 27 then 2 else 0))*1048576+k
def enrich (r : ZL) := r.map (fun p => (order p.1,p.2))
private def den (w : QVec) := w.foldl (fun (t:ℕ) _ q => t.lcm q.den) 1
private def enc (w : QVec) (d : ℕ) := w.toList.foldr (fun p k => let z := p.2.num*((d/p.2.den:ℕ):ℤ); k*17179869184 + p.1 * 4096 + z.natAbs*2 + (if z<0 then 1 else 0)) 0
def generate (n : ℕ) : Array (Array ℕ) := Id.run do
  let mut ps : Std.TreeMap ℕ QVec := ∅
  let mut fs : Array QVec := #[]
  for i in [:n] do
    let mut x : QVec := .ofList ((enrich (FourSyz.vw i)).map fun p => (p.1,(p.2:ℚ)))
    let mut f : QVec := ∅
    for _ in [:ps.size+1] do
      let some (k,u) := x.minEntry? | break
      if let some w := ps.get? k then
        let c := u/w.getD k 1
        x := axpyQ x (-c) w
        f := f.insert k c
      else
        ps := ps.insert k x
        f := f.insert k 1
        break
    fs := fs.push f
  let es := ps.toList.toArray
  let idx : Std.TreeMap ℕ ℕ := .ofList (es.zipIdx.toList.map (fun (v,i) => (v.1,i)))
  let ds := es.map (fun v => den v.2)
  let ws := es.zipIdx.map (fun (v,i) => enc v.2 ds[i]!)
  let wsF := fs.map fun f => f.foldl (fun (t:QVec) k c => let j := idx.getD k 0; t.insert j (c / (ds[j]!:ℚ))) ∅
  return #[es.map Prod.fst, ws, wsF.map den, wsF.map (fun f => enc f (den f))]
open Lean in
elab "relQuarticTable%" k:num start:num len:num : term => do
  let t := generate 9072
  let x := t[k.getNat]!
  let i := start.getNat
  let v := x.extract i (i+len.getNat)
  return toExpr (mkLUT v 16 0 v.size)
def dec : ℕ → ℕ → ZL
| 0,_ => []
| f+1,k => if k=0 then [] else let a := k%17179869184; let z : ℤ := a%4096/2; (a/4096,if a%2=0 then z else -z)::dec f (k/17179869184)
set_option maxHeartbeats 32000000
set_option maxRecDepth 20000
noncomputable section
noncomputable def pTab : LUT := relQuarticTable% 0 0 8036
noncomputable def bTab : LUT := relQuarticTable% 1 0 8036
noncomputable def dTab : LUT := relQuarticTable% 2 0 9072
noncomputable def fTab : LUT := relQuarticTable% 3 0 9072
abbrev piv (i : ℕ) := pTab.atN i
abbrev bRow (i : ℕ) := dec 192 (bTab.atN i)
abbrev fac (i : ℕ) : ℤ := dTab.atN i
abbrev fRow (i : ℕ) := dec 112 (fTab.atN i)
def rowOK (i : ℕ) := onestep (fun j => enrich (FourSyz.vw j)) bRow fac fRow i
#eval let a := (generate 9072)[0]!; (a.size,a[0]!, (List.range 4).map fun q => (a.filter fun k => k/1048576 == q).size)
theorem row_zero_ok : rowOK 0 = true := by decide +kernel
end
end F4Sp3Sp1InstantonComplex.RelQ
