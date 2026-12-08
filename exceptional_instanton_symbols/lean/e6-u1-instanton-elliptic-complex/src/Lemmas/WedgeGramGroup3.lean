import Lemmas.WedgeGramGrade24
import Lemmas.WedgeGramGrade25
import Lemmas.WedgeGramGrade26
import Lemmas.WedgeGramGrade27
import Lemmas.WedgeGramGrade28
import Lemmas.WedgeGramGrade29
import Lemmas.WedgeGramGrade30
import Lemmas.WedgeGramGrade31
namespace E6InstantonComplex.WGPacked.Q
set_option Elab.async false
theorem group3 : ∀ i : Fin 8, test (matrix (Fin.ofNat 64 (24+i.val))) = true := by
  intro i; fin_cases i
  · exact grade24
  · exact grade25
  · exact grade26
  · exact grade27
  · exact grade28
  · exact grade29
  · exact grade30
  · exact grade31
end E6InstantonComplex.WGPacked.Q
