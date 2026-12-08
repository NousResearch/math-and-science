import Lemmas.FourSyzygyFPart2
import Lemmas.FourSyzygyFPart3
import Lemmas.FourSyzygyFPart4
namespace F4Sp3Sp1InstantonComplex.FourSyz
theorem slabF {a b w n : ℕ} (h : ∀ j : Fin b, ∀ i : Fin w, testFast (a+w*j.val+i.val) = true) (lo : a ≤ n) (hi : n < a+w*b) (hw : 0<w) : test n := by
 let j : Fin b := ⟨(n-a)/w,(Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm b w]; omega)⟩
 let i : Fin w := ⟨(n-a)%w,Nat.mod_lt _ hw⟩
 have e : a+w*j.val+i.val=n := by dsimp [j,i]; have := Nat.div_add_mod (n-a) w; omega
 apply fast_sound; simpa only [e] using h j i
macro "segmentFast" H:term : tactic => `(tactic| exact slabF $H (by omega) (by omega) (by decide))
theorem middle (n : ℕ) (lo : 5040≤n) (hi : n<7308) : test n := by
 by_cases e : n<6048
 · segmentFast fPart2
 by_cases e' : n<7056
 · segmentFast fPart3
 segmentFast fPart4
end F4Sp3Sp1InstantonComplex.FourSyz
