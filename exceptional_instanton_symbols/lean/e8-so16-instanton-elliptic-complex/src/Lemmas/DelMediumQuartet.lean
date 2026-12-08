import Lemmas.DelMedium262
import Lemmas.DelMedium268
import Lemmas.DelMedium269A
import Lemmas.DelMedium269B
import Lemmas.QuarticJointAssembly
namespace E8So16InstantonComplex
def deletedMediumQuartet : List (ℕ × ℕ) := [(6890569,262),(7152777,268),(7185553,269),(7189650,269)]
theorem del_medium_quartet : ∀ p ∈ deletedMediumQuartet, qRank true (deletedDecode8 p.1) = p.2 := by
  intro p hp; simp only [deletedMediumQuartet,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl
  · exact del_medium262
  · exact del_medium268
  · exact del_medium269a
  · exact del_medium269b
def deletedLargeQuartet : List (ℕ × ℕ) := [(4793481,730),(6890641,758),(4793490,2065),(7152786,764)]
theorem deleted_total_of_large_quartet (h : ∀ p ∈ deletedLargeQuartet, qRank true (deletedDecode8 p.1) = p.2) : blockTotal 4 true = 936844 := by
  apply deleted_total_of_eight; intro p hp
  have covers : deletedFinalEight.all (fun q => decide (q ∈ deletedMediumQuartet ∨ q ∈ deletedLargeQuartet)) = true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp covers p hp) with hm|hl
  · exact del_medium_quartet _ hm
  · exact h _ hl
end E8So16InstantonComplex
