import Lemmas.QuartLargeData
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def ids : Nat := eval% Large.selected false 11420733682060 1279
def q : Array Nat := eval% Large.matrix false 11420733682060 1279 973
def test (i : Nat) := Large.test false 11420733682060 ids q 973 1279 i
private lemma witness : (List.range 973).all test = true := by decide +kernel
theorem lower : 973 ≤ Module.finrank ℂ (Sparse.space (quartBlock false 11420733682060)) := by
  apply @Large.conclude false 11420733682060 ids q 973 1279
  intro i; exact List.all_eq_true.mp witness i (List.mem_range.mpr i.isLt)
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
