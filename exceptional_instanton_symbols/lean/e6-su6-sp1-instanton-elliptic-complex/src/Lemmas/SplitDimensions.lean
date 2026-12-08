import Lemmas.TransportBridge
import Lemmas.TransportCert
namespace E6Su6Sp1InstantonComplex
theorem split_dimensions : Module.finrank ℝ su6Subspace = Module.finrank ℂ C2s ∧ Module.finrank ℝ su6sp1Subspace = Module.finrank ℂ C2a ∧ Module.finrank ℝ W3_su6 = Module.finrank ℂ (csucc (k:=2) C2s) ∧ Module.finrank ℝ W3 = Module.finrank ℂ C3a := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [←trBaseSu trAllOK]; exact trDim su6Subspace
  · rw [←trBaseFull trAllOK]; exact trDim su6sp1Subspace
  · rw [←trW3Su trAllOK]; exact trDim W3_su6
  · rw [←trW3 trAllOK]; exact trDim W3
end E6Su6Sp1InstantonComplex
