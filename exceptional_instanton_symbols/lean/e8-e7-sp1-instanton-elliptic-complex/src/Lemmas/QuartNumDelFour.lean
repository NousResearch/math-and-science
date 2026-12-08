import Lemmas.QuartNumFullFour
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.MP
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem d0 : (m4.take 2).all (test true) = true := by decide +kernel
private theorem d1 : (m4.drop 2).all (test true) = true := by decide +kernel
theorem delFour {w n : Nat} (h : (w,n) ∈ m4) : Module.finrank ℂ (Sparse.space (quartBlock true w)) = n := by
  rw [←List.take_append_drop 2 m4,List.mem_append] at h; exact h.elim (of_all d0) (of_all d1)
end E8E7Sp1InstantonComplex.Replay.QuartNum.MP
