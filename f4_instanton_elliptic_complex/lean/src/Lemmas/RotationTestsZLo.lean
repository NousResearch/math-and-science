import Lemmas.RotationSparseOps
set_option Elab.async false
set_option maxHeartbeats 80000000
namespace F4InstantonComplex.RotCert
private abbrev C (u : ℕ) := ∀ z : Fin 9, ∀ n m : Fin 27, test u z n m = true
private theorem t19 : C 19 := by intro z; fin_cases z <;> decide +kernel
private theorem t20 : C 20 := by intro z; fin_cases z <;> decide +kernel
private theorem t21 : C 21 := by intro z; fin_cases z <;> decide +kernel
private theorem t22 : C 22 := by intro z; fin_cases z <;> decide +kernel
theorem tests_zlo (a : Fin 4) : ∀ z : Fin 9, ∀ n m : Fin 27, test (19+a.val) z n m = true := by fin_cases a <;> first | exact t19 | exact t20 | exact t21 | exact t22
end F4InstantonComplex.RotCert
