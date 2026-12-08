import Lemmas.WedgeGramGrade08
import Lemmas.WedgeGramGrade09
import Lemmas.WedgeGramGrade10
import Lemmas.WedgeGramGrade11
import Lemmas.WedgeGramGrade12
import Lemmas.WedgeGramGrade13
import Lemmas.WedgeGramGrade14
import Lemmas.WedgeGramGrade15
namespace E6InstantonComplex.WGPacked.Q
theorem group1 : ∀ i : Fin 8, test (matrix (Fin.ofNat 64 (8+i.val))) = true := by
  intro i
  fin_cases i
  · exact grade08
  · exact grade09
  · exact grade10
  · exact grade11
  · exact grade12
  · exact grade13
  · exact grade14
  · exact grade15
end E6InstantonComplex.WGPacked.Q
