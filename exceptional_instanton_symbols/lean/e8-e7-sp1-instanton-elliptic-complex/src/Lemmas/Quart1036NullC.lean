import Lemmas.Quart1036Relations
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private lemma c0 : ∀ i : Fin 4, isNull (32+i.val) = true := by intro i; fin_cases i <;> decide +kernel
private lemma c1 : ∀ i : Fin 4, isNull (36+i.val) = true := by intro i; fin_cases i <;> decide +kernel
private lemma c2 : ∀ i : Fin 4, isNull (40+i.val) = true := by intro i; fin_cases i <;> decide +kernel
private lemma c3 : ∀ i : Fin 4, isNull (44+i.val) = true := by intro i; fin_cases i <;> decide +kernel
lemma nullC (i : Fin 16) : isNull (32+i.val) = true := by
  have h := i.isLt
  by_cases a : i.val < 4
  · exact c0 ⟨i.val,a⟩
  by_cases b : i.val < 8
  · convert c1 ⟨i.val-4,by omega⟩ using 2; dsimp; omega
  by_cases c : i.val < 12
  · convert c2 ⟨i.val-8,by omega⟩ using 2; dsimp; omega
  · convert c3 ⟨i.val-12,by omega⟩ using 2; dsimp; omega
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
