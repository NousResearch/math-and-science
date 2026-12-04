import Lemmas.SLWidthABI
namespace V7.SL.Trial.Width19
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

private theorem coreFrame19 (L : ℕ) (p : Cmd) (v : Mem) (c : Core L v)
    (frame : ∀ i ∈ ([0,4,20,24,25] : List R), avoids i p = true) : Core L (p.eval v) := by
  have keep (i : R) (hi : i ∈ ([0,4,20,24,25] : List R)) : p.eval v i = v i :=
    avoidsFrame p (frame i hi) v
  obtain ⟨hp,hn,ha,hb,hx,hy⟩ := c
  constructor <;> simp (disch := decide) only [keep] <;> assumption

private theorem scalarLoop19 (L W : ℕ) (sc : ScalarCert L W) (w : Mem)
    (c : Core L w) (h8 : (w 8).size ≤ L) :
    writes W (.rep 11 scalar) w ∧ Core L (scalar.eval^[w 11] w) := by
  apply repeatInv (I := Core L) scalar W w (w 11) c
  intro j _ cj
  rw [Function.iterate_succ_apply']
  exact sc _ cj (by rw [iterKeep scalar 8 (by decide) w j]; exact h8)

private theorem rowStep19 (L W : ℕ) (hL : 3≤L) (hw : 2*L+3≤W) (sc : ScalarCert L W)
    (v : Mem) (c : Core L v) (hn : (v 2).size≤L) (h8 : (v 8).size≤L) :
    writes W rowTick v ∧ Core L (rowTick.eval v) := by
  have hLW : L ≤ W := by omega
  have s2 : Nat.size 2 ≤ L := by change 2 ≤ L; omega
  have s1 : Nat.size 1 ≤ L := by change 1 ≤ L; omega
  have prep : writes W rowPrep v := by
    simp +decide only [rowPrep,writes,block,List.foldr,Stmt.eval,Op.val,Function.update,↓reduceDIte,and_true]
    exact ⟨s2.trans hLW, modWidth (by decide : 0 < 2) (s2.trans hLW) _, wideSum hn s2 hw⟩
  let w := rowPrep.eval v
  have cw : Core L w := coreFrame19 L rowPrep v c (by decide)
  have w8 : (w 8).size ≤ L := by change (rowPrep.eval v 8).size ≤ L; rw [avoidsFrame rowPrep (i := 8) (by decide)]; exact h8
  have br : writes W (.cond 12 .skip (.rep 11 scalar)) w ∧ Core L ((Stmt.cond 12 .skip (.rep 11 scalar)).eval w) := by
    change (if w 12 = 0 then True else writes W (.rep 11 scalar) w) ∧ Core L (if w 12 = 0 then w else scalar.eval^[w 11] w)
    by_cases hz : w 12 = 0
    · simpa only [ite_eq_left hz,true_and] using cw
    · simpa only [ite_eq_right hz] using scalarLoop19 L W sc w cw w8
  have cr : Core L (rowCode.eval v) := br.2
  let inc : Cmd := block [.lit 40 1,.set .add 8 8 40]
  have r8 : (rowCode.eval v 8).size ≤ L := by rw [avoidsFrame rowCode (i := 8) (by decide)]; exact h8
  have wi : writes W inc (rowCode.eval v) := by
    simp +decide only [inc,writes,block,List.foldr,Stmt.eval,Op.val,Function.update,↓reduceDIte,and_true]
    exact ⟨s1.trans hLW, wideSum r8 s1 hw⟩
  exact ⟨⟨⟨prep,br.1⟩,wi⟩,coreFrame19 L inc (rowCode.eval v) cr (by decide)⟩

theorem rowsCert19 (L W : ℕ) (hL : 3≤L) (hw : 2*L+3≤W) (sc : ScalarCert L W)
    (v : Mem) (c : Core L v) (hn : (v 2).size≤L) (bound : (v 8+v 9).size≤L) :
    writes W (.rep 9 rowTick) v := by
  refine (repeatInv (I := Core L) rowTick W v (v 9) c ?_).1
  intro j hj cj
  rw [Function.iterate_succ_apply']
  apply rowStep19 L W hL hw sc _ cj
  · rw [iterKeep rowTick 2 (by decide) v j]; exact hn
  · rw [cursor]; exact (Nat.size_le_size (Nat.add_le_add_left hj.le (v 8))).trans bound
end V7.SL.Trial.Width19
