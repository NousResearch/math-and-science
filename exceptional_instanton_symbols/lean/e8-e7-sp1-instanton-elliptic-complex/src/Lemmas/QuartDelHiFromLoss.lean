import Lemmas.QuartDelHiLoss
import Lemmas.QuartDelHi195
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
lemma byLoss {w a n k f p ids : Nat} {q : Array Nat} (hr : valid false (a,f)) (he : QuartSym.canonFast false w = QuartSym.canonFast false a) (hc : chk w = true) (hz : (lost w).all (fun r => (cutR r).isEmpty) = true) (hk : Sparse.rank? 200 (lost w) = some k) (hm : (List.range n).all (Large.test true w ids q n p) = true) (hf : n+k=f) : valid true (w,n) := by
  apply le_antisymm _ (Large.conclude (ids:=ids) (q:=q) (p:=p) (fun i => List.all_eq_true.mp hm _ (List.mem_range.mpr i.isLt)))
  have hw := QuartSym.canon_rank false w
  have ha := QuartSym.canon_rank false a
  rw [←QuartSym.fast_eq] at hw ha
  have hfull : QuartSym.blockRank false w = f := ((hw.symm.trans (congrArg (QuartSym.blockRank false) he)).trans ha).trans hr
  have b := lostBound hc hz; rw [Sparse.table_rank hk,hfull,←hf] at b
  exact Nat.le_of_add_le_add_right b
macro "lossRank" w:num a:num n:num k:num f:num p:num h:term:max : tactic => `(tactic| exact byLoss (w:=$w) (a:=$a) (n:=$n) (k:=$k) (f:=$f) (p:=$p) (ids:=eval% Large.selected true $w $p) (q:=eval% Large.matrix true $w $p $n) $h (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl)
theorem loss194a : valid true (13411520297294,194) := by lossRank 13411520297294 13411386079694 194 1 195 509 Q195.fullRank
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
