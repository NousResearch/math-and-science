import Lemmas.Quart1036Relations
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private lemma d0 : ∀ i : Fin 4, isNull (48+i.val) = true := by intro i; fin_cases i <;> decide +kernel
private lemma d1 : ∀ i : Fin 4, isNull (52+i.val) = true := by intro i; fin_cases i <;> decide +kernel
private lemma d2 : isNull 56 = true := by decide +kernel
private lemma d3 : isNull 57 = true := by decide +kernel
private lemma d4 : isNull 58 = true := by decide +kernel
private lemma d5 : isNull 59 = true := by decide +kernel
private lemma d6 : isNull 60 = true := by decide +kernel
private lemma d7 : isNull 61 = true := by decide +kernel
private lemma d8 : isNull 62 = true := by decide +kernel
private lemma d9 : isNull 63 = true := by decide +kernel
attribute [local irreducible] isNull
lemma nullD (i : Fin 16) : isNull (48+i.val) = true := by
  have h := i.isLt
  by_cases a : i.val < 4
  · exact d0 ⟨i.val,a⟩
  by_cases b : i.val < 8
  · convert d1 ⟨i.val-4,by omega⟩ using 2; dsimp; omega
  · have H : 48+i.val=56 ∨ 48+i.val=57 ∨ 48+i.val=58 ∨ 48+i.val=59 ∨ 48+i.val=60 ∨ 48+i.val=61 ∨ 48+i.val=62 ∨ 48+i.val=63 := by omega
    rcases H with h|h|h|h|h|h|h|h
    · exact h.symm ▸ d2
    · exact h.symm ▸ d3
    · exact h.symm ▸ d4
    · exact h.symm ▸ d5
    · exact h.symm ▸ d6
    · exact h.symm ▸ d7
    · exact h.symm ▸ d8
    · exact h.symm ▸ d9
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
