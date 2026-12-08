import Lemmas.SparseReplay
import Lemmas.RankPairs
namespace E8E7Sp1InstantonComplex.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def permW (i : Nat) : Nat := let p := pairOf (Fin.ofNat 28 i); let neg := i/28%2=1; ((List.range 8).map (fun a => (if a=p.1 ∨ a=p.2 then (if neg then 6 else 0) else (if neg then 2 else 4))*32^a)).sum + (if i < 56 then 2 else 4)*32^8
def vTable : Array Nat := eval% ((List.range 112).map permW).toArray
def wt (i : Nat) := vTable[i]?.getD 0
def wtG (g : G) := let p := (pairs g).head!; wt p.1 + wt p.2.1
def add3 (i j k : Nat) := i + 112*(j+112*k)
def row3 (d : Bool) (g : G) (k : Nat) : Sparse.Row := (pairs g).filterMap fun (i,j,v) => if d && (i == 0 || k == 0) then none else if k < i then some (add3 k i j,v) else if i < k ∧ k < j then some (add3 i k j,-v) else if j < k then some (add3 i j k,v) else none
def add4 (i j k l : Nat) := i+112*(j+112*(k+112*l))
def insert4 (a : Nat) (p : Nat × ℤ) : Option (Nat × ℤ) := let i := p.1%112; let j:=p.1/112%112; let k:=p.1/(112*112); if a < i then some (add4 a i j k,p.2) else if i < a ∧ a < j then some (add4 i a j k,-p.2) else if j < a ∧ a < k then some (add4 i j a k,p.2) else if k < a then some (add4 i j k a,-p.2) else none
def row4 (d : Bool) (g : G) (a b : Nat) : Sparse.Row := if d && a == 0 then [] else (row3 d g b).filterMap (insert4 a)
def gwTab : Array Nat := eval% ((List.finRange 136).map wtG).toArray
def gw (g : G) := gwTab[g.val]?.getD 0
def winv (v : Nat) := ((List.range 112).find? fun i => wt i == v)
def cubIds (d e : Bool) (w : Nat) : List (G × Nat) := (List.finRange 136).filterMap fun g => if e && g.val >= 133 then none else (winv (w-gw g)).bind fun i => if d && i == 0 then none else some (g,i)
def quadIds (d : Bool) (w : Nat) : List (G × Nat × Nat) := (List.finRange 136).flatMap fun g => (List.range 112).filterMap fun a => if (d && a == 0) || gw g + wt a > w then none else (winv (w - (gw g + wt a))).bind fun b => if a < b then some (g,a,b) else none
def cubBlock (d e : Bool) (w : Nat) := (cubIds d e w).map fun (g,i) => row3 d g i
def quartBlock (d : Bool) (w : Nat) := (quadIds d w).map fun (g,a,b) => row4 d g a b
private theorem c1 : Sparse.rank? 128 (cubBlock false true 9150774192326) = some 34 := by decide +kernel
private theorem c2 : Sparse.rank? 128 (cubBlock false false 9150774192326) = some 35 := by decide +kernel
private theorem c3 : Sparse.rank? 128 (cubBlock true false 9150774192326) = some 27 := by decide +kernel
theorem axis_cubic_blocks : Module.finrank ℂ (Sparse.space (cubBlock false true 9150774192326)) = 34 ∧ Module.finrank ℂ (Sparse.space (cubBlock false false 9150774192326)) = 35 ∧ Module.finrank ℂ (Sparse.space (cubBlock true false 9150774192326)) = 27 := ⟨Sparse.table_rank c1,Sparse.table_rank c2,Sparse.table_rank c3⟩
end E8E7Sp1InstantonComplex.Replay
