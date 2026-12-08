import Lemmas.ThreePairA
import Lemmas.ThreePairB
import Lemmas.ThreePairC
import Lemmas.ThreePairCH
import Lemmas.ThreePairD
import Lemmas.ThreePairDH
namespace E6Sp4InstantonComplex.ThreeRow
theorem pairs_eq (g : G) : pairs g = (row2 g).map atom := by
  have hg : g.val < 36 := g.isLt
  by_cases a : g.val < 9
  · exact pairFirst ⟨g.val,a⟩
  by_cases b : g.val < 18
  · have h := pairSecond ⟨g.val-9,by omega⟩; convert h using 2 <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  by_cases c : g.val < 23
  · have h := pairThirdLo ⟨g.val-18,by omega⟩; convert h using 2 <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  by_cases d : g.val < 27
  · have h := pairThirdHi ⟨g.val-23,by omega⟩; convert h using 2 <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  by_cases e : g.val < 32
  · have h := pairFourthLo ⟨g.val-27,by omega⟩; convert h using 2 <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega
  have h := pairFourthHi ⟨g.val-32,by omega⟩; convert h using 2 <;> congr 1 <;> apply Fin.ext <;> dsimp <;> omega
end E6Sp4InstantonComplex.ThreeRow
