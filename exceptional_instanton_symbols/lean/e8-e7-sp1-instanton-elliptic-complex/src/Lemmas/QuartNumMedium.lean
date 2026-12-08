import Lemmas.QuartNumFull24
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.MP
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def m5 : List (Nat × Nat) := [(11145855775248,27),(11212358629842,27),(11278865547792,27),(9221710426508,28),(11208202074574,27)]
def md5 : List (Nat × Nat) := [(11145855775248,27),(11212358629842,27),(11278865547792,27),(9221710426508,27),(11208202074574,27)]
private theorem r2 : m5.all (test false) = true := by decide +kernel
private theorem d0 : (smallfull.take 12).all (test true) = true := by decide +kernel
private theorem d1 : (smallfull.drop 12).all (test true) = true := by decide +kernel
private theorem d2 : md5.all (test true) = true := by decide +kernel
theorem medium29 : (∀ x ∈ m5, Module.finrank ℂ (Sparse.space (quartBlock false x.1)) = x.2) ∧ (∀ x ∈ smallfull ++ md5, Module.finrank ℂ (Sparse.space (quartBlock true x.1)) = x.2) := by
  refine ⟨fun ⟨w,n⟩ h => of_all r2 h,?_⟩
  rintro ⟨w,n⟩ h; rw [←List.take_append_drop 12 smallfull,List.mem_append,List.mem_append] at h
  exact h.elim (fun h => h.elim (of_all d0) (of_all d1)) (of_all d2)
end E8E7Sp1InstantonComplex.Replay.QuartNum.MP
