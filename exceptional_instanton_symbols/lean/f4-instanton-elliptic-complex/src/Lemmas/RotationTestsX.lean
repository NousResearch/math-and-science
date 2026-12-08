import Lemmas.RotationTestsXLo
import Lemmas.RotationTestsXHi
namespace F4InstantonComplex.RotCert
abbrev AllTests (u : ℕ) := ∀ z : Fin 9, ∀ n m : Fin 27, test u z n m = true

theorem tests_first (a : Fin 8) : ∀ z : Fin 9, ∀ n m : Fin 27, test (3+a.val) z n m = true := by
  by_cases h : a.val < 4
  · exact tests_xlo ⟨a.val, h⟩
  · let b : Fin 4 := ⟨a.val - 4, by omega⟩
    rw [show 3 + a.val = 7 + b.val by dsimp [b]; omega]
    exact tests_xhi b
end F4InstantonComplex.RotCert
