import Lemmas.RotationSparseOps
set_option Elab.async false
set_option maxHeartbeats 80000000
namespace F4InstantonComplex.RotCert
private abbrev C (u : ℕ) := ∀ z : Fin 9, ∀ n m : Fin 27, test u z n m = true
private theorem t3 : C 3 := by intro z; fin_cases z <;> decide +kernel
private theorem t4 : C 4 := by intro z; fin_cases z <;> decide +kernel
private theorem t5 : C 5 := by intro z; fin_cases z <;> decide +kernel
private theorem t6 : C 6 := by intro z; fin_cases z <;> decide +kernel
theorem tests_xlo (a : Fin 4) : ∀ z : Fin 9, ∀ n m : Fin 27, test (3+a.val) z n m = true := by fin_cases a <;> first | exact t3 | exact t4 | exact t5 | exact t6
end F4InstantonComplex.RotCert
