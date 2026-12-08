import Lemmas.QuartDelHiFromLoss
import Lemmas.QuartDelHi327
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
set_option Elab.async false
def smallTest (rs : List Sparse.Row) (use q : Array Nat) (k p i : Nat) := let j := use[i]!; j < rs.length && Large.imageBits (Large.func q k p) rs[j]! == (1<<<i)
lemma smallBound {w k p : Nat} {use q : Array Nat} (h : (List.range k).all (smallTest (lost w) use q k p) = true) : k ≤ Module.finrank ℂ (Sparse.space (lost w)) := by
  let rs := lost w
  let r (i : Fin k) := rs[use[i.val]!]!
  have H (i : Fin k) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
  apply Large.lower rs r _ (Large.func q k p)
  · intro i; exact (beq_iff_eq.mp (H i).2).trans (by simp [Nat.shiftLeft_eq])
  · intro i; have hj : use[i.val]! < rs.length := of_decide_eq_true (H i).1
    simp only [r,getElem!_pos, hj]; exact List.getElem_mem _
def mkSmall (w k p : Nat) := let (use,q) := Large.rhs p (lost w); (use, ((List.range ((p+31)/32)).map (fun i => (List.range 32).foldr (fun j z => (z<<<k)+q[32*i+j]?.getD 0) 0)).toArray)
lemma byBounds {w a n k f : Nat} (hr : valid false (a,f)) (he : QuartSym.canonFast false w = QuartSym.canonFast false a) (hc : chk w = true) (hz : (lost w).all (fun r => (cutR r).isEmpty) = true) (hk : k ≤ Module.finrank ℂ (Sparse.space (lost w))) (hm : n ≤ QuartSym.blockRank true w) (hf : n+k=f) : valid true (w,n) := by
  apply le_antisymm _ hm
  have hw := QuartSym.canon_rank false w
  have ha := QuartSym.canon_rank false a
  rw [←QuartSym.fast_eq] at hw ha
  have hfull : QuartSym.blockRank false w = f := ((hw.symm.trans (congrArg (QuartSym.blockRank false) he)).trans ha).trans hr
  have b := lostBound hc hz; rw [hfull,←hf] at b
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left hk _).trans b)
macro "smallGap" w:num a:num n:num k:num f:num p:num h:term:max : tactic => `(tactic| exact byBounds (w:=$w) (a:=$a) (n:=$n) (k:=$k) (f:=$f) $h (by decide +kernel) (by decide +kernel) (by decide +kernel) (smallBound (p:=97) (use:=eval% (mkSmall $w $k 97).1) (q:=eval% (mkSmall $w $k 97).2) (by decide +kernel)) (Large.conclude (p:=$p) (ids:=eval% Large.selected true $w $p) (q:=eval% Large.matrix true $w $p $n) (by have z : (List.range $n).all (Large.test true $w (eval% Large.selected true $w $p) (eval% Large.matrix true $w $p $n) $n $p) = true := by decide +kernel; intro i; exact List.all_eq_true.mp z _ (List.mem_range.mpr i.isLt))) rfl)
#eval [11349935995210,11420733686028,11420733682060].map (fun w => (Large.rhs 97 (lost w)).1.size)
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
