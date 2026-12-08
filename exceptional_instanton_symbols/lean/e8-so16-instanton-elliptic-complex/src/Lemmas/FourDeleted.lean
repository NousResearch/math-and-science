import Lemmas.DelMediumQuartet
import Lemmas.DeletedBig730
import Lemmas.DeletedBig758
import Lemmas.DeletedBig764
import Lemmas.CentralDeleted
namespace E8So16InstantonComplex
theorem rank_four_deleted : blockTotal 4 true = 936844 := by
  apply deleted_total_of_large_quartet
  intro p hp
  simp only [deletedLargeQuartet, List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact deleted_big730
  · exact deleted_big758
  · exact central_deleted
  · exact deleted_big764
end E8So16InstantonComplex
