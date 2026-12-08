import Lemmas.QuartNumFull24
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.MP
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def m4 : List (Nat × Nat) := [(13344879030800,53),(13411381885394,53),(13477888803344,53),(13407225330126,60)]
private theorem r0 : (m4.take 2).all (test false) = true := by decide +kernel
private theorem r1 : (m4.drop 2).all (test false) = true := by decide +kernel
theorem fullFour {w n : Nat} (h : (w,n) ∈ m4) : Module.finrank ℂ (Sparse.space (quartBlock false w)) = n := by
  rw [←List.take_append_drop 2 m4,List.mem_append] at h; exact h.elim (of_all r0) (of_all r1)
end E8E7Sp1InstantonComplex.Replay.QuartNum.MP
