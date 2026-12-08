import Lemmas.QuartDelNextWitness
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
set_option Elab.async false
def ent (j : Nat) := upper[j]!
macro "delW" i:num : tactic => `(tactic| exact ofW (p:=129) (c:=eval% mkW (ent $i).1 (ent $i).2 129) (by decide +kernel))
theorem upperRow0 : valid true (ent 0) := by delW 0
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
