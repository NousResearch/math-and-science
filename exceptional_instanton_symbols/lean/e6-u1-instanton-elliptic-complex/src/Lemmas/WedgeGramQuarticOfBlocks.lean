import Lemmas.TFGram0
import Lemmas.TFGram1
import Lemmas.TFGram2
import Lemmas.TFGram3
import Lemmas.TFGram4
import Lemmas.TFGram5
import Lemmas.TFGram6
import Lemmas.TFGram7
import Lemmas.TFGram8
import Lemmas.TFGram9
import Lemmas.WedgeGramSupport
namespace E6InstantonComplex
attribute [local irreducible] TFGramBlock wgC wgBlock wgGrade
private theorem gathered : ∀ i : Fin 10, TFGramBlock i.val := by
  intro i; fin_cases i
  · exact tfGram0
  · exact tfGram1
  · exact tfGram2
  · exact tfGram3
  · exact tfGram4
  · exact tfGram5
  · exact tfGram6
  · exact tfGram7
  · exact tfGram8
  · exact tfGram9
private theorem rawGramOK : WGGramOK := tfFullGram gathered
theorem wgQuartic_of_blocks (B : ∀ g, wgIP (wgBlock g) = 0) : wgC * wgP wgC = 0 := wgQuartic_of_integer rawGramOK (wgInt_of_blocks (wgOff_of_support wgSupport) B)
end E6InstantonComplex
