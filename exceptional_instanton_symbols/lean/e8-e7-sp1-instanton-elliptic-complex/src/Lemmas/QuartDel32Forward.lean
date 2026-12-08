import Lemmas.QuartDel32Core
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
theorem ofF {w n p : Nat} {c : WCert} (h : let rs := MP.rows true w; let cs := cr c; (List.range n).all (Large.test true w c.ids c.q n p) && cs.all (fun r => Dep.test rs r.head!.1 r) && (Dep.keep cs rs.length).length == n) : valid true (w,n) := by
  simp only [Bool.and_eq_true_iff,List.all_eq_true,beq_iff_eq] at h
  apply le_antisymm _ (Large.conclude (ids:=c.ids) (q:=c.q) (p:=p) (fun i => h.1.1 i.val (List.mem_range.mpr i.isLt)))
  change Module.finrank ℂ (Sparse.space (quartBlock true w)) ≤ n
  rw [blockEq,MP.same,←h.2]; exact Dep.upperC (le_refl _) h.1.2
def mkF (w n p : Nat) : WCert := ⟨Large.selected true w p,Large.matrix true w p n,(Dep.ker (MP.rows true w)).map Chunks.encRow⟩
macro "delF" i:num : tactic => `(tactic| exact ofF (p:=129) (c:=eval% mkF (ent $i).1 (ent $i).2 129) (by decide +kernel))
theorem forwardOne : valid true (ent 1) := by delF 1
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
