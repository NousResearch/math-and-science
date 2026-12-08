import Lemmas.QuartDelNextUpperData
import Lemmas.QuartLargeData
import Lemmas.QuartFullNextUpper
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
open Chunks Dep Large
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
structure WCert where
  ids : Nat
  q : Array Nat
  deps : List Nat
  deriving Inhabited, Lean.ToExpr
def mkW (w n p : Nat) : WCert := ⟨selected true w p,matrix true w p n,(ker (MP.rows true w).reverse).map encRow⟩
def cr (c : WCert) := c.deps.map (unRow 1500)
def checkW (w n p : Nat) (c : WCert) := let rs := (MP.rows true w).reverse; let cs := cr c; (List.range n).all (Large.test true w c.ids c.q n p) && cs.all (fun r => Dep.test rs r.head!.1 r) && (Dep.keep cs rs.length).length == n
lemma ofW {w n p : Nat} {c : WCert} (h : checkW w n p c = true) : valid true (w,n) := by
  simp only [checkW,Bool.and_eq_true_iff,List.all_eq_true,beq_iff_eq] at h
  apply le_antisymm _ (Large.conclude (ids:=c.ids) (q:=c.q) (p:=p) (fun i => h.1.1 i.val (List.mem_range.mpr i.isLt)))
  change Module.finrank ℂ (Sparse.space (quartBlock true w)) ≤ n
  rw [blockEq,MP.same,←h.2]
  have he : Sparse.space (MP.rows true w).reverse = Sparse.space (MP.rows true w) := by simp [Sparse.space]
  rw [←he]; exact upperC (le_refl _) h.1.2
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
