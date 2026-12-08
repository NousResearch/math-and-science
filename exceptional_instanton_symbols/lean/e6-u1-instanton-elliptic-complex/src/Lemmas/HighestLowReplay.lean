import Lemmas.HighestLowPairExact
import Lemmas.HighestLowLiteralPass
namespace E6InstantonComplex.HB.Low
private theorem allHits (b c : IX) (ha : active b c) : check (target b c) (witness b c) = true := by
 apply Bool.and_eq_true_iff.mpr
 refine ⟨retained b c ha,?_⟩
 have hp := pass_literal b c ha
 rw [show literal = cached by funext a d; exact literal_ok a d] at hp
 exact hp
theorem hit (j : Fin 7) (hj : j.val < 2) (u : Head j) : check u.1.1 (witness (u.1.1.1 1) (u.1.1.1 2)) = true := by
 let t := u.1.1
 have h0 : t.1 0=0 := u.2
 have hw := u.1.2.1; change highestWeight (t.1 0) + (highestWeight (t.1 1) + highestWeight (t.1 2)) = (j.val:ℤ)-1 at hw
 rw [h0,(highestWeight_top 0).2 rfl] at hw
 have hb := t.2 (by decide : (0:Fin 3)<1); rw [h0] at hb
 have hh := allHits (t.1 1) (t.1 2) ⟨hb,t.2 (by decide : (1:Fin 3)<2),by omega⟩
 rw [target_eq t h0] at hh; exact hh
end E6InstantonComplex.HB.Low
