import Lemmas.ChartAdBatchA
import Lemmas.ChartAdBatchB
import Lemmas.ChartAdBatchC
import Lemmas.ChartAdBatchD
import Lemmas.ChartAdSound
namespace E6InstantonComplex
open ChartAd
private theorem idx {j : Fin 27} (n : ℕ) (hl : n ≤ j.val) (hr : j.val < n+4) : ∃ t : Fin 4, Fin.ofNat 27 (n+t.val) = j := by
  refine ⟨⟨j.val-n,by omega⟩, Fin.ext ?_⟩
  change (n+(j.val-n))%27 = j.val
  rw [Nat.add_sub_of_le hl, Nat.mod_eq_of_lt j.isLt]
theorem albertElementaryActions (j : Fin 27) (hj : 11 ≤ j.val) : HasElementaryPencilAction j := by
  apply elementary_of_bracket j hj
  intro k
  apply checkB_sound
  by_cases a : j.val < 15
  · obtain ⟨t,ht⟩ := idx 11 hj a
    rw [←ht]; exact batchA t k
  by_cases b : j.val < 19
  · obtain ⟨t,ht⟩ := idx 15 (by omega) b
    rw [←ht]; exact batchB t k
  by_cases c : j.val < 23
  · obtain ⟨t,ht⟩ := idx 19 (by omega) c
    rw [←ht]; exact batchC t k
  obtain ⟨t,ht⟩ := idx 23 (by omega) j.isLt
  rw [←ht]; exact batchD t k
end E6InstantonComplex
