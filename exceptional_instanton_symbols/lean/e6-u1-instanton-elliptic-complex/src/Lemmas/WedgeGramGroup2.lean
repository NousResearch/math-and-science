import Lemmas.WedgeGramGrade16
import Lemmas.WedgeGramGrade17
import Lemmas.WedgeGramGrade18
import Lemmas.WedgeGramGrade19
import Lemmas.WedgeGramGrade20
import Lemmas.WedgeGramGrade21
import Lemmas.WedgeGramGrade22
import Lemmas.WedgeGramGrade23
namespace E6InstantonComplex.WGPacked.Q
theorem group2 : ∀ i : Fin 8, test (matrix (Fin.ofNat 64 (16+i.val))) = true := by
  intro i; fin_cases i
  · exact grade16
  · exact grade17
  · exact grade18
  · exact grade19
  · exact grade20
  · exact grade21
  · exact grade22
  · exact grade23
end E6InstantonComplex.WGPacked.Q
