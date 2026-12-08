import Lemmas.SpinThree
import Lemmas.FullThree
import Lemmas.DeletedThree
namespace E7Spin12Sp1InstantonComplex
theorem cubic_ranks : Module.finrank ℂ (csucc C2s) = 4224 ∧ Module.finrank ℂ C3a = 4352 ∧ Module.finrank ℂ (C3a.map (erase 0)) = 4283 := ⟨spin_three, full_three, deleted_three⟩
end E7Spin12Sp1InstantonComplex
