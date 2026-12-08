import Lemmas.SplitIndependent
import Lemmas.SplitSp3Three
import Lemmas.SplitAllThree
import Lemmas.SplitAllFour
namespace F4Sp3Sp1InstantonComplex
theorem split_full : Module.finrank ℂ C2s = 21 ∧ Module.finrank ℂ C2a = 24 ∧ Module.finrank ℂ (csucc (k:=2) C2s) = 588 ∧ Module.finrank ℂ C3a = 644 ∧ Module.finrank ℂ C4a = 8036 := by
  let e (g : Fin 21) : Fin 24 := ⟨g.val, by omega⟩
  have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (fun z : Fin 24 => z.val) h)
  exact ⟨finrank_span_eq_card (split_independent.comp e he), finrank_span_eq_card split_independent, split_sp3_three, split_all_three, split_all_four⟩
end F4Sp3Sp1InstantonComplex
