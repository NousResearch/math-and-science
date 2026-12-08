import Lemmas.QuartDelLossMinor
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
lemma lowerAll {w n p ids : Nat} {q : Array Nat} (h : (List.range n).all (Large.test true w ids q n p) = true) : n ≤ QuartSym.blockRank true w := Large.conclude (ids:=ids) (q:=q) (p:=p) (fun i => List.all_eq_true.mp h _ (List.mem_range.mpr i.isLt))
macro "gapRank" w:num a:num n:num k:num f:num p:num h:term:max : tactic => `(tactic| exact byBounds (w:=$w) (a:=$a) (n:=$n) (k:=$k) (f:=$f) $h (by decide +kernel) (by decide +kernel) (by decide +kernel) (smallBound (p:=97) (use:=eval% (mkSmall $w $k 97).1) (q:=eval% (mkSmall $w $k 97).2) (by decide +kernel)) (lowerAll (p:=$p) (ids:=eval% Large.selected true $w $p) (q:=eval% Large.matrix true $w $p $n) (by decide +kernel)) rfl)
private theorem t0 : valid true (11349935995210,292) := by gapRank 11349935995210 11491669780810 292 35 327 509 Next327A.fullRank
private theorem t1 : valid true (11420733686028,292) := by gapRank 11420733686028 11558172635528 292 35 327 509 Next327B.fullRank
def loss292s : List Nat := [11349935995210,11420733686028]
theorem rank292s {w : Nat} (h : w ∈ loss292s) : valid true (w,292) := by
  simp only [loss292s,List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with rfl|rfl
  · exact t0
  · exact t1
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
