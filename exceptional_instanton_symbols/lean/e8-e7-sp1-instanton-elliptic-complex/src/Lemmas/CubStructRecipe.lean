import Lemmas.CubStructChart
namespace E8E7Sp1InstantonComplex.CubStruct
open Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def coeff (m : U) (g : G) (a : U) : ℤ := if g.val < 7 then let p := pairOf (pairIx m); bSign m * (if g.val=p.1 ∨ g.val=p.2 then 3 else -1) else (if m.val<56 then 4 else -4) * splitOp g a m
def makeRecipe (m : U) := (cubIds false false (gw 133 + wt m.val)).filterMap fun (g,a) => if g.val=133 then none else let c := coeff m g (Fin.ofNat 112 a); some ((c+8).toNat + 16*(a + 112*g.val))
def slice (j : ℕ) := ((List.range 14).map (fun i => makeRecipe (Fin.ofNat 112 (14*j+i)))).toArray
def data (j : ℕ) : Array (List ℕ) := match j with
| 0 => eval% slice 0
| 1 => eval% slice 1
| 2 => eval% slice 2
| 3 => eval% slice 3
| 4 => eval% slice 4
| 5 => eval% slice 5
| 6 => eval% slice 6
| _ => eval% slice 7
def recipe (m : U) : List (ℤ × Sparse.Row) := ((data (m.val/14))[m.val%14]?.getD []).filterMap fun z => let g := Fin.ofNat 136 (z/1792); if g.val=133 then none else some ((z%16:ℤ)-8,row3 false g (z/16%112))
def syzOK (m : U) := chartOK m (recipe m)
theorem recipe_only (m : U) (p : ℤ × Sparse.Row) (hp : p ∈ recipe m) : ∃ (g : G) (a : U), g ≠ 133 ∧ p.2 = row3 false g a.val := by
  obtain ⟨z,_,hh⟩ := List.mem_filterMap.mp hp; dsimp only at hh; split at hh <;> try contradiction
  rename_i h; cases hh; exact ⟨Fin.ofNat 136 (z/1792),Fin.ofNat 112 (z/16),fun e => h (congrArg Fin.val e),rfl⟩
end E8E7Sp1InstantonComplex.CubStruct
