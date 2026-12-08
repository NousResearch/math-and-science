import Lemmas.SplitTripleRows
namespace F4Sp3Sp1InstantonComplex.C3Sparse
open ZRows
abbrev QVec := Std.TreeMap ℕ ℚ
abbrev ZList := List (ℕ × ℤ)
def axpyQ (x : QVec) (c : ℚ) (y : QVec) := y.foldl (fun t k v => let a := t.getD k 0 + c*v; if a == 0 then t.erase k else t.insert k a) x
def genTables (vs : Array ZList) : Array (Array ℕ) := Id.run do
 let mut piv : Std.TreeMap ℕ (QVec × QVec) := ∅
 let mut ff : Array QVec := #[]
 for (v,i) in vs.zipIdx do
  let mut x : QVec := .ofList (v.map fun (k,z) => (k,(z:ℚ)))
  let mut y : QVec := (∅ : QVec).insert i 1
  let mut f : QVec := ∅
  for _ in [:piv.size+1] do
   let some (k,u) := x.minEntry? | break
   if let some (w,h) := piv.get? k then
    let c := u / w.getD k 1
    x := axpyQ x (-c) w
    y := axpyQ y (-c) h
    f := f.insert k c
   else
    piv := piv.insert k (x,y)
    f := f.insert k 1
    break
  ff := ff.push f
 let es := piv.toList.toArray
 let idx : Std.TreeMap ℕ ℕ := .ofList (es.zipIdx.toList.map fun (e,i) => (e.1,i))
 let denom := fun (x : QVec) => x.foldl (fun d _ q => d.lcm q.den) (1:ℕ)
 let dz := es.map fun (_,w,_) => denom w
 let encode := fun (x : QVec) (d : ℕ) => x.toList.foldr (fun p t => let z := p.2.num*((d/p.2.den:ℕ):ℤ); (((t:ℕ)*2^32 + p.1*4096 + z.natAbs*2 + (if z<0 then 1 else 0)))) 0
 let ww := es.zipIdx.map fun ((_,w,_),i) => encode w dz[i]!
 let gg := es.zipIdx.map fun ((_,_,h),i) => axpyQ ∅ (dz[i]!:ℚ) h
 let ee := gg.map denom
 let fg := ff.map fun f => f.foldl (fun (t:QVec) k c => let i := idx.getD k 0; t.insert i (c / (dz[i]!:ℚ))) ∅
 let dd := fg.map denom
 return #[ww,es.map Prod.fst,dd,(fg.zip dd).map (fun (x,d) => encode x d),ee,(gg.zip ee).map (fun (x,e) => encode x e)]
def rowPair (n : ℕ) : U × Fin 24 := (Fin.ofNat 28 (n/24),Fin.ofNat 24 n)
def inputs : Array ZList := (Array.range 672).map (fun n => rows (rowPair n))
inductive LUT where
| tip (x : ℕ)
| fork (m : ℕ) (l r : LUT)
deriving Lean.ToExpr, Inhabited
def LUT.atN (n : ℕ) : LUT → ℕ
| .tip x => x
| .fork m l r => if n < m then l.atN n else r.atN n
def mkLUT (v : Array ℕ) : ℕ → ℕ → ℕ → LUT
| 0,i,_ => .tip (v.getD i 0)
| f+1,i,j => if j ≤ i+1 then .tip (v.getD i 0) else let m := (i+j)/2; .fork m (mkLUT v f i m) (mkLUT v f m j)
open Lean in
elab "sparseTable%" k:num : term => do
 let a := (genTables inputs)[k.getNat]!
 return toExpr (mkLUT a 16 0 a.size)
def pivT : LUT := sparseTable% 1
def piv (i : Fin 644) := pivT.atN i.val
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
private lemma piv_adj : ∀ i : Fin 643, pivT.atN i.val < pivT.atN (i.val+1) := by decide +kernel
theorem piv_strict : StrictMono piv := Fin.strictMono_iff_lt_succ.mpr piv_adj
end F4Sp3Sp1InstantonComplex.C3Sparse
