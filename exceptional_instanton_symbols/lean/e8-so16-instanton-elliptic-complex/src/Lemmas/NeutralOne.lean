import Lemmas.NeutralLifts
open Lean Elab Term Meta
namespace E8So16InstantonComplex.Neutral
abbrev DTab := Std.TreeMap ℕ (ℕ × R)
def track (D : DTab) : ℕ → R → List ℕ → R × List ℕ
| 0,x,used => (x,used)
| _+1,[],used => ([],used)
| n+1,(i,b)::x,used => match D[i.val]? with
  | some (_,(j,a)::y) => if i=j then track D n (Stream.esc a b x y) (i.val::used) else ((i,b)::x,used)
  | _ => ((i,b)::x,used)
def addP (state : DTab × List ℕ) (f : Bool) (q : ℕ × R) :=
  let r := (track state.1 817 q.2 []).1
  match r with
  | [] => state
  | (i,_)::_ => (state.1.insert i.val (q.1,r),if f then q.1::state.2 else state.2)
def propose (m : Fin 128) := Id.run do
  let (l,e) := items.partition (fun q => survives m q.1)
  let ord (l : List (ℕ × R)) := l.mergeSort (fun x y => x.2.length ≤ y.2.length)
  let init : DTab × List ℕ := (∅,[])
  let (D,free) := (ord e).foldl (addP · true ·) ((ord l).foldl (addP · false ·) init)
  let mut use : Std.TreeSet ℕ := ∅
  for (_,r) in e do
    let (_,u) := track D 817 r []; for p in u do use := use.insert p
  for (j,k,_) in D.toList.reverse do
    if use.contains j then
      let (_,u) := track D 817 (getR k) []; for p in u do if p < j then use := use.insert p
  return (free,D.toList.filter (fun q => use.contains q.1))
elab "neutralBank " m:num : term => Stream.quoteTree (propose (Fin.ofNat 128 m.getNat)).2
elab "neutralFree " m:num : term => return toExpr (propose (Fin.ofNat 128 m.getNat)).1
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
def bankC : Bank := neutralBank 95
def freeC : List ℕ := neutralFree 95
set_option Elab.async false
private theorem hpc : bankC.items.all (pivotOK 95 freeC bankC) := by decide +kernel
private theorem hec : (erased 95).all (fun k => red bankC 816 817 (getR k) == some []) := by decide +kernel
theorem cap_one : qRank false W ≤ axisRank c W + 1 := by
  have h := loss_of_lifts 95 freeC bankC (List.all_eq_true.mp hpc) (fun k hk => beq_iff_eq.mp (List.all_eq_true.mp hec k hk))
  exact (by decide +kernel : (95 : Fin 128) = c) ▸ (show qRank false W ≤ axisRank 95 W + 1 from h)
end E8So16InstantonComplex.Neutral
