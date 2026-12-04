import Lemmas.StackBinaryHorner
namespace V7.Block
variable {k l : ℕ}
def Cmd.rename (f : Fin k → Fin l) : Cmd k → Cmd l
  | .nop => .nop | .push i b => .push (f i) b
  | .seq a b => .seq (a.rename f) (b.rename f)
  | .branch d i e z o => .branch d (f i) (e.rename f) (z.rename f) (o.rename f)
  | .loop d i z o => .loop d (f i) (z.rename f) (o.rename f)
theorem Exec.rename (f : Fin k → Fin l) (E : Mem k → Mem l) (get : ∀ m i, E m (f i) = m i) (set : ∀ m i v, wr (E m) (f i) v = E (wr m i v)) {c m s n} (h : Exec c m s n) : Exec (c.rename f) (E m) s (E n) := by
  have tail (d m i bs) : readTail d (E m) (f i) bs = E (readTail d m i bs) := by cases d <;> simp [readTail,set,wr] at *
  induction h with
  | nop => exact .nop _
  | push m i v => simpa [Cmd.rename,get,←set,wr] using (Exec.push (E m) (f i) v)
  | seq a b ia ib => exact .seq ia ib
  | branchNil hm _ ih => exact .branchNil ((get ..).trans hm) ih
  | @branchCons d i e z o m v vs s r hm a ih => apply Exec.branchCons ((get ..).trans hm); rw [tail]; cases v <;> exact ih
  | loopNil hm => exact .loopNil ((get ..).trans hm)
  | @loopCons d i z o m v vs s n t r hm _ _ ia ib => apply Exec.loopCons ((get ..).trans hm) _ ib; rw [tail]; cases v <;> exact ia
noncomputable def mix (f : Fin k ↪ Fin l) (m : Mem l) (r : Mem k) : Mem l := fun j => if h : ∃ i, f i = j then r h.choose else m j
@[simp] theorem mix_get (f : Fin k ↪ Fin l) (m r i) : mix f m r (f i) = r i := by
  unfold mix; split
  next h => rw [f.injective h.choose_spec]
  next h => exact (h ⟨i,rfl⟩).elim
theorem mix_set (f : Fin k ↪ Fin l) (m r i v) : wr (mix f m r) (f i) v = mix f m (wr r i v) := by
  funext j; by_cases eq : j = f i
  · subst j; simp [wr]
  · change Function.update _ _ _ j = _; rw [Function.update_of_ne eq]; unfold mix; split
    next h => exact (Function.update_of_ne (by intro hh; exact eq (h.choose_spec.symm.trans (congrArg f hh))) ..).symm
    next => rfl
theorem Runs.embed (f : Fin k ↪ Fin l) (frame : Mem l) {c m B n} (h : Runs c m B n) : Runs (c.rename f) (mix f frame m) B (mix f frame n) := by
  obtain ⟨s,hs,he⟩ := h; exact ⟨s,hs,he.rename f (mix f frame) (mix_get f frame) (mix_set f frame)⟩
end V7.Block
