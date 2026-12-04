import Lemmas.SLWidthABI

namespace V7.SL.Trial.Width19
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

theorem scalarCert19 (L W : ℕ) (hL : 3 ≤ L) (hw : 2*L+3 ≤ W)
    (tick : TickCert L W) : ScalarCert L W := by
  intro v hv h8
  have hLW : L ≤ W := by omega
  have initWrites : writes W scalarInit v := by
    have hl := (Init.size_self_le ((v 8).size)).trans (h8.trans hLW)
    have hone : Nat.size 1 ≤ W := (show 1 ≤ 3 by decide).trans (hL.trans hLW)
    unfold scalarInit
    stepWidths
    exact ⟨hv.x.trans hLW, hv.y.trans hLW, hl, hone, subWidth hl 1⟩
  let w := scalarInit.eval v
  have frame (r : R) (h : avoids r scalarInit = true) : w r = v r :=
    avoidsFrame scalarInit h v
  have base : Core L w := by
    constructor <;> simp (disch := decide) only [frame]
    all_goals first | exact hv.pos | exact hv.n | exact hv.a | exact hv.b | exact hv.x | exact hv.y
  have qx : (w 21).size ≤ L := by
    dsimp only [w]; unfold scalarInit; trialCalc; exact hv.x
  have qy : (w 22).size ≤ L := by
    dsimp only [w]; unfold scalarInit; trialCalc; exact hv.y
  have cursorBound : (w 8).size ≤ L := by rw [frame 8 (by decide)]; exact h8
  have count : w 10 = (v 8).size - 1 := by dsimp only [w]; unfold scalarInit; trialCalc
  let I := fun t : Mem => Core L t ∧ t 10 ≤ L
  have start : I w := ⟨base, count ▸ (Nat.sub_le ..).trans h8⟩
  obtain ⟨allTicks, last⟩ := repeatInv (I := I) bitTick W w (w 10) start (by
    intro j _ hj
    obtain ⟨hjCore, hjCount⟩ := hj
    obtain ⟨hwrite, hcore⟩ := tick (bitTick.eval^[j] w) hjCore
      (by rw [iterKeep bitTick 21 (by decide)]; exact qx)
      (by rw [iterKeep bitTick 22 (by decide)]; exact qy)
      (by rw [iterKeep bitTick 8 (by decide)]; exact cursorBound) hjCount
    rw [Function.iterate_succ_apply']
    exact ⟨hwrite, hcore, (tickCount _).le.trans ((Nat.sub_le ..).trans hjCount)⟩)
  exact ⟨⟨initWrites, allTicks⟩, last.1⟩
end V7.SL.Trial.Width19
