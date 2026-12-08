import Lemmas.CubNumGroup
namespace E8E7Sp1InstantonComplex.CubNum
set_option maxHeartbeats 0
set_option maxRecDepth 8192
noncomputable def seg (e d : Bool) (b n : Nat) := ((List.range' b n).map fun i => Module.finrank ℂ (Sparse.space (rows e d i))).sum
lemma single {e d : Bool} {b n : Nat} (h : Sparse.rank? 128 (rows e d b) = some n) : seg e d b 1 = n := by simpa [seg,List.range'_succ] using Sparse.table_rank h
lemma glue {e d : Bool} {b x y m n : Nat} (h : seg e d b x = m) (k : seg e d (b+x) y = n) : seg e d b (x+y) = m+n := by unfold seg at *; rw [←List.range'_append,List.map_append,List.sum_append,Nat.one_mul,h,k]
theorem of_seg {e d : Bool} {n : Nat} (h : seg e d 0 512 = n) : idealDim e 3 d = n := by rw [grouped,List.range_eq_range']; exact h
open Lean Elab Command
private def cn (x : Nat) := Syntax.mkNumLit (toString x)
private def cName (s : Name) (x n : Nat) := mkIdent (Name.mkSimple (s!"{s}_b{x}n{n}"))
elab "cubCert" t:ident e:num d:num a:num p:num : command => do
  let ev := e.getNat != 0; let dv := d.getNat != 0; let lo := a.getNat; let dep := p.getNat
  let es ← if ev then `(true) else `(false)
  let ds ← if dv then `(true) else `(false)
  let ns := (List.range (2^dep)).map fun i => (Sparse.rank? 128 (rows ev dv (lo+i))).getD 100000
  for j in [0:dep+1] do
    let len := 2^j
    for k in [0:2^(dep-j)] do
      let b := lo + k*len; let r := (ns.drop (k*len) |>.take len).sum
      let nm := if j=dep then t else cName t.getId b len
      let bs := cn b; let ls := cn len; let rs := cn r
      if j=0 then
        elabCommand (← `(theorem $nm : seg $es $ds $bs $ls = $rs := single (by decide +kernel)))
      else
        let left := cName t.getId b (len/2); let right := cName t.getId (b+len/2) (len/2)
        elabCommand (← `(theorem $nm : seg $es $ds $bs $ls = $rs := glue $left $right))
end E8E7Sp1InstantonComplex.CubNum
