import Lemmas.LowRankCert
namespace E7Su8InstantonComplex.LowRankCert
open Std.DTreeMap.Internal
inductive Snapshot where
  | nil
  | node (n k : ℕ) (r : Row) (l h : Snapshot)
  deriving DecidableEq, Lean.ToExpr, Inhabited, Repr
abbrev RawTree := Impl ℕ (fun _ => Row)
def snap : RawTree → Snapshot
  | .leaf => .nil
  | .inner n k r l h => .node n k r (snap l) (snap h)
def tree : Snapshot → RawTree
  | .nil => .leaf
  | .node n k r l h => .inner n k r (tree l) (tree h)
theorem tree_snap (t : RawTree) : tree (snap t) = t := by induction t <;> simp [tree, snap, *]
def frozen (t : Tab) := snap t.inner.inner
def Valid (s : Snapshot) := ∃ t, frozen t = s
def load (s : Snapshot) (h : Valid s) : Tab := ⟨⟨tree s,by obtain ⟨⟨⟨t,ht⟩⟩,rfl⟩ := h; change (tree (snap t)).WF; rw [tree_snap]; exact ht⟩⟩
lemma load_frozen (t : Tab) {s} (e : frozen t = s) (h : Valid s) : load s h = t := by
  subst s; obtain ⟨⟨t,ht⟩⟩ := t; unfold load; dsimp only [frozen]; congr 2; exact tree_snap t
lemma build_append (f : ℕ) (t : Tab) (rs ss : List Row) : build f t (rs ++ ss) = (build f t rs).bind (fun u => build f u ss) := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih => simp only [List.cons_append,build,Option.bind_assoc]; apply Option.bind_congr; intro u _; exact ih u
lemma certified_chunk {o : Option Tab} {s : Snapshot} (h : o.map frozen = some s) : Valid s := by cases o with | none => contradiction | some t => exact ⟨t,Option.some.inj h⟩
theorem resume_chunk {o : Option Tab} {s u : Snapshot} {f : ℕ} {batch : List Row} (h : o.map frozen = some s) (e : (build f (load s (certified_chunk h)) batch).map frozen = some u) : (o.bind (fun t => build f t batch)).map frozen = some u := by
  cases o with
  | none => contradiction
  | some t => simpa only [load_frozen t (Option.some.inj h),Option.bind_some] using e
end E7Su8InstantonComplex.LowRankCert
