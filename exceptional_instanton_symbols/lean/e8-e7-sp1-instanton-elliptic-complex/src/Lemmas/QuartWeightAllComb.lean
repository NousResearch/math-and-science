import Lemmas.QuartWeightSourceChecks
namespace E8E7Sp1InstantonComplex.QuartWeights
open Lean Elab Command
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
run_cmd for i in [:20] do
  let n := Syntax.mkNumLit (toString i)
  let nm := mkIdent (Name.mkSimple ("cg" ++ toString i))
  elabCommand (← `(lemma $nm : gp (pairReps[$n]!) = true := by decide +kernel))
attribute [local irreducible] gp
private lemma doneC (i : Fin 20) : gp (pairReps[i.val]!) = true := by
  fin_cases i <;> first | exact cg0 | exact cg1 | exact cg2 | exact cg3 | exact cg4 | exact cg5 | exact cg6 | exact cg7 | exact cg8 | exact cg9 | exact cg10 | exact cg11 | exact cg12 | exact cg13 | exact cg14 | exact cg15 | exact cg16 | exact cg17 | exact cg18 | exact cg19
theorem weight_combinations (p : Nat) (hp : p ∈ pairReps) (g : Nat) (hg : g ∈ genReps) : combinationsOK p g = true := by
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hp
  have hn : pairReps.length = 20 := by decide
  have h := doneC ⟨i,by omega⟩
  change gp pairReps[i]! = true at h
  simp only [getElem!_pos, hi, he] at h
  unfold gp at h
  simpa only [combinationsOK,comboQ,codesQ_eq] using List.all_eq_true.mp h g hg
end E8E7Sp1InstantonComplex.QuartWeights
