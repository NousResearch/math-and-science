import Lemmas.QuartZeroFullSyzBase
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem lowerS : 196 ≤ Module.finrank ℂ (Sparse.space S) := by
  apply lowerS_of
  have h : ∀ j : Fin 13, (List.range' (16*j.val) (min 16 (196-16*j.val))).all ts = true := by intro j; fin_cases j <;> decide +kernel
  intro i
  have hj : i.val/16 < 13 := by have := i.isLt; omega
  apply List.all_eq_true.mp (h ⟨i.val/16,hj⟩)
  exact List.mem_range'.mpr ⟨i.val%16,by have := i.isLt; dsimp; omega,by dsimp; omega⟩
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
