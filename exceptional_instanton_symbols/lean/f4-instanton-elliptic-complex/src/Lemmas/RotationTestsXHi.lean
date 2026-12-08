import Lemmas.RotationSparseOps
set_option Elab.async false
set_option maxHeartbeats 80000000
namespace F4InstantonComplex.RotCert
private abbrev C (u : ℕ) := ∀ z : Fin 9, ∀ n m : Fin 27, test u z n m = true
private theorem t7 : C 7 := by intro z; fin_cases z <;> decide +kernel
private theorem t8 : C 8 := by intro z; fin_cases z <;> decide +kernel
private theorem t9 : C 9 := by intro z; fin_cases z <;> decide +kernel
private theorem t10 : C 10 := by intro z; fin_cases z <;> decide +kernel
theorem tests_xhi (a : Fin 4) : ∀ z : Fin 9, ∀ n m : Fin 27, test (7+a.val) z n m = true := by fin_cases a <;> first | exact t7 | exact t8 | exact t9 | exact t10
end F4InstantonComplex.RotCert
