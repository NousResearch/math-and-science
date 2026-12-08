import Lemmas.SplitPivotCert
import Lemmas.SplitSparseDual
namespace F4Sp3Sp1InstantonComplex
theorem split_independent : LinearIndependent ℂ splitForm := by
  apply LinearIndependent.of_comp (LinearMap.funLeft ℂ ℂ pivotTuple)
  exact sparse_dual_sound (fun j k => splitEntry j (pivotLo k) (pivotHi k)) pivotDual pivotDiag (by decide +kernel) split_pivot_cert

theorem split_two_ranks : Module.finrank ℂ C2s = 21 ∧ Module.finrank ℂ C2a = 24 := by
  let e (g : Fin 21) : Fin 24 := ⟨g.val, by omega⟩
  have he : Function.Injective e := fun _ _ h => Fin.ext (congrArg (fun z : Fin 24 => z.val) h)
  exact ⟨finrank_span_eq_card (split_independent.comp e he), finrank_span_eq_card split_independent⟩
#print axioms split_two_ranks
end F4Sp3Sp1InstantonComplex
