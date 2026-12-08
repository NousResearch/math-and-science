import Lemmas.RotationTestsX
import Lemmas.RotationTestsYLo
import Lemmas.RotationTestsYHi
import Lemmas.RotationTestsZLo
import Lemmas.RotationTestsZHi
namespace F4InstantonComplex.RotCert

theorem tests_all (i : Fin 26) (hi : 2 ≤ i.val) (k : Fin 9) (n m : Fin 27) : test (i.val+1) k n m = true := by
  by_cases hx : i.val < 10
  · let a : Fin 8 := ⟨i.val - 2, by omega⟩
    rw [show i.val + 1 = 3 + a.val by dsimp [a]; omega]
    exact tests_first a k n m
  by_cases hy₁ : i.val < 14
  · let a : Fin 4 := ⟨i.val - 10, by omega⟩
    rw [show i.val + 1 = 11 + a.val by dsimp [a]; omega]
    exact tests_ylo a k n m
  by_cases hy₂ : i.val < 18
  · let a : Fin 4 := ⟨i.val - 14, by omega⟩
    rw [show i.val + 1 = 15 + a.val by dsimp [a]; omega]
    exact tests_yhi a k n m
  by_cases hz₁ : i.val < 22
  · let a : Fin 4 := ⟨i.val - 18, by omega⟩
    rw [show i.val + 1 = 19 + a.val by dsimp [a]; omega]
    exact tests_zlo a k n m
  · let a : Fin 4 := ⟨i.val - 22, by omega⟩
    rw [show i.val + 1 = 23 + a.val by dsimp [a]; omega]
    exact tests_zhi a k n m
end F4InstantonComplex.RotCert
