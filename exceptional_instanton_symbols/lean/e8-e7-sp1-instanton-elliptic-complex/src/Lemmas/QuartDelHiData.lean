import Lemmas.QuartDel32Forward
import Lemmas.QuartFullNextDual
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
def bigValues : List (Nat × Nat) := eval% (group 103 4000).map fun w => (w,(Sparse.rank? 3000 (Dual.dual (MP.rows true w))).getD 10000)
#eval bigValues.take 10
#eval (bigValues.drop 10).take 10
#eval (bigValues.drop 20).take 10
#eval bigValues.drop 30
theorem bigShape : bigValues.length = 40 ∧ (bigValues.map Prod.fst).Nodup ∧ bigValues.all (fun e => e.2 < 10000) = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
