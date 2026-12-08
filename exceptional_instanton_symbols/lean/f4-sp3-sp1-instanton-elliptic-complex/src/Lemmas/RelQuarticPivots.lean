import Lemmas.RelQuarticWitness
namespace F4Sp3Sp1InstantonComplex.RelQ
open ZRows
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
noncomputable section
def digit (k j : ℕ) := (k/32^(3-j))%32
def goodp (j : ℕ) : Bool := let k := piv j % 1048576; decide (digit k 0 < digit k 1 ∧ digit k 1 < digit k 2 ∧ digit k 2 < digit k 3 ∧ digit k 3 < 28) && decide (order k = piv j) && (piv j < piv (j+1) || j == 8035) && checkPivot (bRow j) (piv j) id && decide (hits k 21 = (decide (6820 ≤ j ∧ j < 7416 ∨ 8012 ≤ j))) && decide (hits k 27 = decide (7416 ≤ j))
def pPart (i : Fin 126) := (List.range' (i.val*64) 64).all (fun j => decide (8036 ≤ j) || goodp j)
theorem all_pivots (j : Fin 8036) : goodp j = true := by
  have h (i : Fin 126) : pPart i = true := by fin_cases i <;> decide +kernel
  let i : Fin 126 := ⟨j.val/64, by omega⟩
  have hm : j.val ∈ List.range' (i.val*64) 64 := List.mem_range'.mpr ⟨j.val%64,by omega,by dsimp [i]; omega⟩
  have hh := List.all_eq_true.mp (h i) j.val hm
  simpa only [show ¬8036 ≤ j.val by omega,decide_false,Bool.false_or] using hh
end
end F4Sp3Sp1InstantonComplex.RelQ
