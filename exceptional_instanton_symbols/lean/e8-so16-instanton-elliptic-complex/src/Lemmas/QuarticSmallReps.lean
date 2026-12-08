import Lemmas.QuarticSmallRepsDiagonal
import Lemmas.QuarticSmallRepsKneser
import Lemmas.QuarticOrbitCount
namespace E8So16InstantonComplex
def srSixWeight : Fin 6 → Weight 4 := ![smallDiagWeight 0,smallDiagWeight 1,![2,2,2,2,2,2,0,0],smallDiagWeight 2,srOne,smallDiagWeight 3]
def srSixVal : Fin 6 → ℕ := ![1,6,16,22,27,28]
def srSixDeleted : Fin 6 → ℕ := ![0,0,15,15,0,21]
theorem quartic_six_certificates (i : Fin 6) : quarticPredict (srSixWeight i) = srSixVal i ∧ qRank false (srSixWeight i) = srSixVal i ∧ qRank true (srSixWeight i) = srSixDeleted i := by
  refine ⟨(by decide +kernel : ∀ i, quarticPredict (srSixWeight i) = srSixVal i) i,?_⟩
  fin_cases i
  · exact ⟨quartic_small_diagonal_ranks 0 false,quartic_small_diagonal_ranks 0 true⟩
  · exact ⟨quartic_small_diagonal_ranks 1 false,quartic_small_diagonal_ranks 1 true⟩
  · exact ⟨quartic_small_sixteen false,quartic_small_sixteen true⟩
  · exact ⟨quartic_small_diagonal_ranks 2 false,quartic_small_diagonal_ranks 2 true⟩
  · exact ⟨quartic_small_kneser false,quartic_small_kneser true⟩
  · exact ⟨quartic_small_diagonal_ranks 3 false,quartic_small_diagonal_ranks 3 true⟩
lemma quartic_six_witnesses (r : ℕ) (h : r ∈ ([1,6,16,22,27,28] : List ℕ)) : ∃ w : Weight 4, quarticPredict w = r ∧ qRank false w = r := by
  have he : [1,6,16,22,27,28] = (List.finRange 6).map srSixVal := by decide +kernel
  rw [he] at h; obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,(quartic_six_certificates i).1,(quartic_six_certificates i).2.1⟩
end E8So16InstantonComplex
