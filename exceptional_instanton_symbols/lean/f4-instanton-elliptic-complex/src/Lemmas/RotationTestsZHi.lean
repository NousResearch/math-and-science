import Lemmas.RotationSparseOps
set_option Elab.async false
set_option maxHeartbeats 80000000
namespace F4InstantonComplex.RotCert
private abbrev C (u : ℕ) := ∀ z : Fin 9, ∀ n m : Fin 27, test u z n m = true
private theorem t23 : C 23 := by intro z; fin_cases z <;> decide +kernel
private theorem t24 : C 24 := by intro z; fin_cases z <;> decide +kernel
private theorem t25 : C 25 := by intro z; fin_cases z <;> decide +kernel
private theorem t26 : C 26 := by intro z; fin_cases z <;> decide +kernel
theorem tests_zhi (a : Fin 4) : ∀ z : Fin 9, ∀ n m : Fin 27, test (23+a.val) z n m = true := by fin_cases a <;> first | exact t23 | exact t24 | exact t25 | exact t26
end F4InstantonComplex.RotCert
