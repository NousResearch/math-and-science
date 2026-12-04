import Lemmas.SLChordWidth
import Lemmas.SLDblWidth
namespace V7.SL.Trial
open GuardNat
set_option maxRecDepth 8000
lemma inverseResult (v:Mem) (hN:0<v 0) : invCode.eval v 49 ≤ v 0 := by
  let w := invLoop.eval v
  have h : SmallReg (v 0) (eReg w) := invTraceSmall v _ _ rfl hN
  let value : Except ℕ ℕ → ℕ := fun e => match e with | .ok x => x | .error x => x
  have eq : value (invRead (invOut.eval w)) = invCode.eval v 49 := by unfold invRead;split <;> rfl
  rw [←eq,outRuns];split <;> (try split) <;> first | exact h.a | exact h.u | exact Nat.zero_le _
lemma dblResult (v:Mem) (hn:0<v 0) : dblCode.eval v 24 < v 0 ∧ dblCode.eval v 25 < v 0 := by
  change (Ppt (dblCode.eval v)).1 < v 0 ∧ (Ppt (dblCode.eval v)).2 < v 0; rw [dblRuns];exact ⟨Nat.mod_lt _ hn,Nat.mod_lt _ hn⟩
lemma chordResult (v:Mem) (hn:0<v 0) : chordCode.eval v 24 < v 0 ∧ chordCode.eval v 25 < v 0 := by
  change (Ppt (chordCode.eval v)).1 < v 0 ∧ (Ppt (chordCode.eval v)).2 < v 0; rw [chordRuns];exact ⟨Nat.mod_lt _ hn,Nat.mod_lt _ hn⟩
end V7.SL.Trial
