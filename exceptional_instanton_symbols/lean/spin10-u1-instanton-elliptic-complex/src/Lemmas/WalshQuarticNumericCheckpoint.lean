import Lemmas.WalshQuarticNumeric
namespace Spin10InstantonComplex.WQ
open SparseRank
abbrev C := Col Nat
def step : Nat → List C → Nat × List C
 | 0,xs => (0,xs)
 | _+1,[] => (0,[])
 | n+1,p::xs => match pivot? p with
   | none => step n xs
   | some i => let q := step n (xs.map (clear i p)); (q.1+1,q.2)
theorem step_ok (n : Nat) (xs : List C) : rank xs = (step n xs).1 + rank (step n xs).2 := by
 induction n generalizing xs with
 | zero => simp [step]
 | succ n ih => cases xs with
   | nil => simp [step,rank,run]
   | cons p xs => cases hp : pivot? p with
     | none => simpa [rank,run,step,hp] using ih xs
     | some i =>
       have h : rank (p::xs) = rank (xs.map (clear i p))+1 := by simp [rank,run,hp]
       rw [h,ih]; simp only [step,hp]; omega
theorem checkpoint_link (xs : List C) (k : Nat) (p : Nat × List C) (h : step k xs = p) : rank xs = p.1 + rank p.2 := by rw [step_ok k xs,h]
open Lean Elab Command
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
elab "ckRank " nm:ident w:num d:term "," n:num k:num : command => do
 let start := mkIdent (nm.getId.appendAfter "_start")
 elabCommand (← `(def $start : List C := eval% ((groups $w).map (col $d))))
 let hstart := mkIdent (nm.getId.appendAfter "_start_eq")
 elabCommand (← `(theorem $hstart : (groups $w).map (col $d) = $start := by decide +kernel))
 let mut st : TSyntax `term := ← `($start)
 let mut links : Array (TSyntax `Lean.Parser.Tactic.rwRule) := #[(← `(Lean.Parser.Tactic.rwRule| $hstart:term))]
 for i in [:n.getNat] do
  let next := mkIdent (nm.getId.appendAfter s!"_s{i}")
  elabCommand (← `(def $next : Nat × List C := eval% (step $k $st)))
  let hn := mkIdent (nm.getId.appendAfter s!"_e{i}")
  elabCommand (← `(theorem $hn : step $k $st = $next := by decide +kernel))
  let hl := mkIdent (nm.getId.appendAfter s!"_link{i}")
  elabCommand (← `(theorem $hl : rank $st = ($next).1 + rank ($next).2 := checkpoint_link _ _ _ $hn))
  links := links.push (← `(Lean.Parser.Tactic.rwRule| $hl:term))
  st ← `(($next).2)
 elabCommand (← `(theorem $nm : rank ((groups $w).map (col $d)) = eval% (rank ((groups $w).map (col $d))) := by rw [$[$links],*] <;> decide +kernel))
ckRank heavy_full 74907 false, 25 4
ckRank heavy_deleted 74907 true, 25 4
theorem heavy_pair : rp 74907 = (81,80) := Prod.ext heavy_full heavy_deleted
end Spin10InstantonComplex.WQ
