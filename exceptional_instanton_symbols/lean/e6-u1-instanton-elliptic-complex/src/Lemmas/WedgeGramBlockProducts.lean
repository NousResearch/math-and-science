import Lemmas.WedgeGramSupport
import Lemmas.WedgeGramAssemble
import Lemmas.WedgeGramGroup0
import Lemmas.WedgeGramGroup1
import Lemmas.WedgeGramGroup2
import Lemmas.WedgeGramGroup3
namespace E6InstantonComplex
open WGPacked.Q
theorem wgBlockProducts (g : WGGrade) : wgIP (wgBlock g) = 0 := assemble group0 group1 group2 group3 g
#print axioms wgBlockProducts
end E6InstantonComplex
