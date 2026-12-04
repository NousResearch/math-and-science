import Lemmas.SLWidthABI

namespace V7.SL.Trial.Width19
set_option maxRecDepth 8000

theorem tickCert19 (L W : ℕ) (hL : 3 ≤ L) (hw : 2*L+3 ≤ W) (curve : CurveCert L W) : TickCert L W := by
  intro v hc h21 h22 h8 h10
  have lw : L ≤ W := by omega
  have prep : writes W bitPrep v := by
    have small : (v 10 - 1).size ≤ v 10 - 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    have quotient := (Nat.size_le_size (Nat.div_le_self (v 8) (2^(v 10-1)))).trans (h8.trans lw)
    have rem := (Nat.size_le_size (Nat.mod_le (v 8 / 2^(v 10-1)) 2)).trans quotient
    unfold bitPrep
    simp +decide only [writes, block, List.foldr, Stmt.eval, Op.val, Function.update, ↓reduceDIte, and_true, Nat.size_pow]
    refine ⟨?_, ?_, ?_, quotient, ?_, rem⟩
    · exact (by decide : 1 ≤ 3).trans (hL.trans lw)
    · omega
    · omega
    · exact (by decide : 2 ≤ 3).trans (hL.trans lw)
  let w := bitPrep.eval v
  have frame (i : R) (hi : avoids i bitPrep = true) : w i = v i := avoidsFrame _ hi v
  have cw : Core L w := by
    rcases hc with ⟨p,n,a,b,x,y⟩
    constructor <;> rw [frame _ (by decide)] <;> assumption
  have point := curve w cw (by rw [frame _ (by decide)]; exact h21) (by rw [frame _ (by decide)]; exact h22)
  change (writes W bitPrep v ∧ (if w 48 = 0 then writes W curveCode w else True)) ∧ Core L (if w 48 = 0 then curveCode.eval w else w)
  by_cases h : w 48 = 0
  · simpa only [h, ite_true] using And.intro (And.intro prep point.1) point.2
  · simpa only [h, ite_false] using And.intro (And.intro prep True.intro) cw
end V7.SL.Trial.Width19
