import Lemmas.DiagIntegerA
import Lemmas.DiagIntegerB
import Lemmas.DiagIntegerC
import Lemmas.DiagIntegerD
import Lemmas.DiagIntegerE
import Lemmas.DiagIntegerF
import Lemmas.DiagIntegerG
import Lemmas.DiagIntegerH
namespace F4InstantonComplex.FrameCert.Diag
private theorem chunk {a n : ℕ} (H : ∀ i : Fin 4, allOK (a+i.val) = true) (lo : a ≤ n) (hi : n < a+4) : allOK n = true := by
  let i : Fin 4 := ⟨n-a,by omega⟩
  have e : n = a+i.val := by dsimp [i]; omega
  rw [e]; exact H i

theorem allOK_grades (h : Fin 32) : allOK h.val = true := by
  by_cases a : h.val < 4
  · exact gradesA ⟨h.val,a⟩
  by_cases b : h.val < 8
  · exact chunk gradesB (by omega) b
  by_cases c : h.val < 12
  · exact chunk gradesC (by omega) c
  by_cases d : h.val < 16
  · exact chunk gradesD (by omega) d
  by_cases e : h.val < 20
  · exact chunk gradesE (by omega) e
  by_cases f : h.val < 24
  · exact chunk gradesF (by omega) f
  by_cases g : h.val < 28
  · exact chunk gradesG (by omega) g
  exact chunk gradesH (by omega) h.isLt
end F4InstantonComplex.FrameCert.Diag
