import Lemmas.CubicFull
import Lemmas.CubicDeleted
namespace E7Su8InstantonComplex
theorem cubic_ranks : Module.finrank ℂ C3a = 4340 ∧ Module.finrank ℂ (C3a.map (erase 0)) = 4277 := ⟨cubic_full,cubic_deleted⟩
end E7Su8InstantonComplex
