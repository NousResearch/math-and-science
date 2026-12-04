import Lemmas.StackBlockLinks
namespace V7.Block
variable {k : ℕ}
def pick {α : Type} (b : Bool) (z o : α) := if b then o else z
def readTail (pop : Bool) (m : Mem k) (i : Fin k) (bs : List Bool) := if pop then Function.update m i bs else m
inductive Exec {k : ℕ} : Cmd k → Mem k → ℕ → Mem k → Prop where
 | nop (m) : Exec .nop m 1 m
 | push (m) (i) (v) : Exec (.push i v) m 1 (Function.update m i (v :: m i))
 | seq {a b m n r s t} : Exec a m s n → Exec b n t r → Exec (.seq a b) m (s+t) r
 | branchNil {d i e z o m s r} : m i = [] → Exec e m s r → Exec (.branch d i e z o) m (s+1) r
 | branchCons {d i e z o m v vs s r} : m i = v::vs → Exec (pick v z o) (readTail d m i vs) s r → Exec (.branch d i e z o) m (s+1) r
 | loopNil {d i z o m} : m i = [] → Exec (.loop d i z o) m 1 m
 | loopCons {d i z o m v vs s n t r} : m i = v::vs → Exec (pick v z o) (readTail d m i vs) s n → Exec (.loop d i z o) n t r → Exec (.loop d i z o) m ((s+t)+1) r
variable {P : StackProg}
private theorem stepNil {j e z o : Fin P.q} {i} {d} {m : Store P} (h : P.op j = lower P.hk (.test d i e z o)) (hm : m i = []) : stackStep P (j,m) = some (e,m) := by cases d <;> simp [stackStep,h,lower,hm]
private theorem stepCons {j e z o : Fin P.q} {i} {d v vs} {m : Store P} (h : P.op j = lower P.hk (.test d i e z o)) (hm : m i = v::vs) : stackStep P (j,m) = some (pick v z o,readTail d m i vs) := by cases d <;> simp [stackStep,h,lower,hm,pick,readTail]
theorem execLinked {c : Cmd P.k} {m n : Store P} {s : ℕ} (a : Exec c m s n) : ∀ {f x}, Linked P c f x → advances (stackStep P) s (f (entry c),m) (x,n) := by
  induction a with
  | nop m =>
    intro f x h; refine ⟨_,?_,rfl⟩
    have he := h (); simp only [stackStep,entry,he,emit,I.map,after,lower]
    cases m ⟨0,P.hk⟩ with | nil => rfl | cons b bs => cases b <;> rfl
  | push m i v =>
    intro f x h; refine ⟨_,?_,rfl⟩; simp [stackStep,entry,h (),emit,I.map,after,lower]
  | seq a b ia ib => intro f x h; exact advanceAppend (ia (seqLinks h).1) (ib (seqLinks h).2)
  | branchNil hm a ih => intro f x h; exact ⟨_, stepNil (h none) hm, ih (branchLinks h).1⟩
  | @branchCons d i e z o m v vs s r hm a ih =>
    intro f x h; cases v
    · exact ⟨_,stepCons (h none) hm,ih (branchLinks h).2.1⟩
    · exact ⟨_,stepCons (h none) hm,ih (branchLinks h).2.2⟩
  | loopNil hm => intro f x h; exact ⟨_,stepNil (h none) hm,rfl⟩
  | @loopCons d i z o m v vs s n t r hm a b ia ib =>
    intro f x h; cases v
    · exact ⟨_,stepCons (h none) hm,advanceAppend (ia (loopLinks h).1) (ib h)⟩
    · exact ⟨_,stepCons (h none) hm,advanceAppend (ia (loopLinks h).2) (ib h)⟩
theorem compiledOutputs {k} (hk : 0 < k) (c : Cmd k) (N d s : ℕ) (m : Mem k) (he : Exec c (fun i => if i.val=0 then N.bits else []) s m) (ho : m ⟨0,hk⟩ = d.bits) : stackOutputs (program hk c) N s d := by
  let P := program hk c
  have run := execLinked (P := P) he (programLinked hk c)
  have heq : lab c (some (entry c)) = (⟨0,P.hq⟩ : Fin P.q) := Fin.ext (labelStart _)
  change advances _ _ (lab c (some (entry c)),_) _ at run
  rw [heq] at run
  refine ⟨(lab c none,m),run,?_,ho⟩
  have hhalt : (program hk c).op (lab c none) = .halt := by simp [program]
  simp [stackStep,hhalt]
end V7.Block
