import Lemmas.RotationSparseOps
set_option Elab.async false
set_option maxHeartbeats 80000000
namespace F4InstantonComplex.RotCert
private abbrev C (u : ℕ) := ∀ z : Fin 9, ∀ n m : Fin 27, test u z n m = true
private theorem t11 : C 11 := by intro z; fin_cases z <;> decide +kernel
private theorem t12 : C 12 := by intro z; fin_cases z <;> decide +kernel
private theorem t13 : C 13 := by intro z; fin_cases z <;> decide +kernel
private theorem t14 : C 14 := by intro z; fin_cases z <;> decide +kernel
theorem tests_ylo (a : Fin 4) : ∀ z : Fin 9, ∀ n m : Fin 27, test (11+a.val) z n m = true := by fin_cases a <;> first | exact t11 | exact t12 | exact t13 | exact t14
end F4InstantonComplex.RotCert
