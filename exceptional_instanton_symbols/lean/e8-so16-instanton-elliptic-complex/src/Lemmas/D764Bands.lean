import Lemmas.D764Packer
namespace E8So16InstantonComplex.D764
open QuarticSparse RelLoss Sparse
abbrev w : Weight 4 := ![2,2,2,2,2,2,3,3]
private theorem hw : W = w := by decide +kernel
def band (k : ℕ) := ((List.finRange 120).drop k).take 10 |>.flatMap (runGen false w)
lemma cap (hs : ∀ i : Fin 12, checkGroup (band (10*i.val))) : qRank false W ≤ qRank true W + 1 := by
  apply cert_bound _ free E; apply Bool.and_eq_true_iff.mpr; constructor
  · decide +kernel
  · apply List.all_eq_true.mpr; intro x hx
    obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hx
    let i : Fin 12 := ⟨g.val/10,by have := g.isLt; omega⟩
    apply sound _ (hs i) x
    apply List.mem_flatMap.mpr; refine ⟨g,?_,?_⟩
    · have eq : ∀ g : Fin 120, g ∈ ((List.finRange 120).drop (10*(g.val/10))).take 10 := by decide +kernel
      exact eq g
    · simpa only [hw] using hg
end E8So16InstantonComplex.D764
