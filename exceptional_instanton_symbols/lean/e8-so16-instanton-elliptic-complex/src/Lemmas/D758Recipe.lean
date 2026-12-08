import Lemmas.D758Minor
import Lemmas.RelLossChunks
import Lemmas.StreamTranspose
namespace E8So16InstantonComplex.D758
open Sparse QuarticSparse RelLoss
abbrev ZM := Std.TreeMap ℕ ℤ
abbrev Hist := ZM × ZM
abbrev Piv := Std.TreeMap ℕ Hist
def upd (s : ZM) (i : ℕ) (v : ℤ) := if v=0 then s.erase i else s.insert i v
def ax (a : ℤ) (x : ZM) (y : ZM) := y.foldl (fun (t : ZM) i v => upd t i (t.getD i 0 + a*v)) x
def insertRow : ℕ → Piv → Hist → Option (Piv ⊕ ZM)
| 0, _, _ => none
| n+1, d, (x,r) => match x.minEntry? with
  | none => some (.inr r)
  | some (i,b) => match d[i]? with
    | none => some (.inl (d.insert i (x,r)))
    | some (p,s) => let a := p.getD i 0; if a=0 || b%a != 0 then none else insertRow n d (ax (-(b/a)) x p, ax (-(b/a)) r s)
def make := Id.run do
  let l := fastInput false w; let t := Stream.tab l.get
  let mut d : Piv := ∅; let mut f : List RelLoss.Id := []; let mut e : List Eqn := []; let mut failures := 0
  let xs := t.toList.mergeSort (fun p q => (if p.1%128==0 then 1000 else 0) + p.2.length ≤ (if q.1%128==0 then 1000 else 0) + q.2.length)
  for (k,y) in xs do
    let x := Std.TreeMap.ofList (y.map fun v => (v.1.val,v.2)); let r : ZM := (∅ : ZM).insert k 1
    match insertRow 817 d (x,r) with
    | some (.inl d') => d := d'; if k%128==0 then f := (Fin.ofNat Size k)::f
    | some (.inr z) => if k%128==0 then e := (Fin.ofNat Size k, z.getD k 0, ((z.erase k).toList.map fun p => (Fin.ofNat Size p.1, -p.2)))::e
    | none => failures := failures+1
  return (f,e,failures)
open Lean Elab Term Meta
elab "free758" : term => return toExpr make.1
elab "rels758" : term => do
  let mut es := #[]
  for e in make.2.1 do es := es.push (← mkAuxDefinitionFor (← Lean.Core.mkFreshUserName `eq758) (toExpr e) (compile := true))
  mkListLit (toTypeExpr Eqn) es.toList
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option Elab.async false
def free : List RelLoss.Id := free758
def eqs : List Eqn := rels758
theorem good : free.length = 7 ∧ eqs.all (fun e => e.2.1 != 0 && e.2.2.all (fun z => keep z.1 || free.contains z.1)) := by decide +kernel
end E8So16InstantonComplex.D758
