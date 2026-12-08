import Lemmas.QuarticSparseSixteen
import Lemmas.QuarticSparseTwentyTwo
import Lemmas.QuarticSparseTwentySeven
import Lemmas.QuarticSparseTwentyEight
import Lemmas.QuarticSparseSeventyOne
import Lemmas.QuarticSparseNinety
import Lemmas.QuarticSparseDeletedTwoTen
import Lemmas.QuarticSparseDeletedTwoThirtyFour
namespace E8So16InstantonComplex.QuarticSparse
private noncomputable abbrev qr (d : Bool) (w : Weight 4) := ((quarticBlockZ d w).map (Int.cast : ℤ → ℂ)).rank
theorem paired_ranks (d : Bool) :
  qr d ![2,2,2,2,2,2,0,0] = (if d then 15 else 16) ∧
  qr d ![2,2,2,1,1,1,1,0] = (if d then 15 else 22) ∧
  qr d (fun _ => 1) = (if d then 0 else 27) ∧
  qr d ![3,1,1,1,1,1,1,1] = (if d then 21 else 28) ∧
  qr d ![2,2,2,2,2,1,1,0] = (if d then 64 else 71) ∧
  qr d ![2,2,1,1,1,1,1,1] = (if d then 56 else 90) ∧
  qr d ![2,2,2,2,2,2,2,0] = (if d then 210 else 217) ∧
  qr d ![2,2,2,2,1,1,1,1] = (if d then 234 else 269) :=
  ⟨rank16 d,rank22 d,rank27 d,rank28 d,rank71 d,rank90 d,by cases d <;> first | exact full217 | exact deleted210,by cases d <;> first | exact full269 | exact deleted234⟩
end E8So16InstantonComplex.QuarticSparse
