import Lemmas.D764C0
import Lemmas.D764C123
import Lemmas.D764C4567
import Lemmas.D764C891011
import Lemmas.D764CLast
import Lemmas.QuarticXorRank
namespace E8So16InstantonComplex.D764
open QuarticSparse RelLoss
private theorem checked (i : Fin 12) : (band (10*i.val)).all quick := by
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
lemma atMostOne : qRank false W ≤ qRank true W + 1 := by
  apply cert_bound _ free E; apply Bool.and_eq_true_iff.mpr; constructor
  · decide +kernel
  · apply List.all_eq_true.mpr; intro x hx
    obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hx
    let i : Fin 12 := ⟨g.val/10,by have := g.isLt; omega⟩
    apply quick_ok; apply List.all_eq_true.mp (checked i)
    apply List.mem_flatMap.mpr; refine ⟨g,?_,?_⟩
    · have eq : ∀ g : Fin 120, g ∈ ((List.finRange 120).drop (10*(g.val/10))).take 10 := by decide +kernel
      exact eq g
    · have hw : W = w := by decide +kernel
      simpa only [hw] using hg
theorem loss : qRank true W + 1 = qRank false (![2,2,2,2,2,2,1,1] : Weight 4) := by
  have h := drop; have u := atMostOne
  have e : W = xorWeight 95 (![2,2,2,2,2,2,1,1] : Weight 4) := by decide +kernel
  have f : qRank false W = qRank false (![2,2,2,2,2,2,1,1] : Weight 4) := by rw [e]; exact quartic_xor_rank _ _
  omega
end E8So16InstantonComplex.D764
