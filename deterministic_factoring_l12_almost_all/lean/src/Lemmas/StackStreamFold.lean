import Lemmas.StackBlockExecution
namespace V7.Block
variable {k : ℕ}
def Runs (c : Cmd k) (m : Mem k) (B : ℕ) (n : Mem k) := ∃ s, s ≤ B ∧ Exec c m s n
namespace Runs
theorem exactRun {c : Cmd k} {m s n} (h : Exec c m s n) : Runs c m s n := ⟨s,le_rfl,h⟩
theorem mono {c : Cmd k} {m a b n} (h : Runs c m a n) (hab : a ≤ b) : Runs c m b n := by obtain ⟨s,h',he⟩ := h; exact ⟨s,h'.trans hab,he⟩
theorem seq {a b : Cmd k} {m n o s t} (ha : Runs a m s n) (hb : Runs b n t o) : Runs (.seq a b) m (s+t) o := by obtain ⟨u,hu,eu⟩ := ha; obtain ⟨v,hv,ev⟩ := hb; exact ⟨_,Nat.add_le_add hu hv,.seq eu ev⟩
theorem branchNil {d i e z o m s r} (hm : m i = []) (h : Runs (k := k) e m s r) : Runs (.branch d i e z o) m (s+1) r := by obtain ⟨t,ht,et⟩ := h;exact ⟨_,by omega,.branchNil hm et⟩
theorem branchCons {d i e z o m v vs s r} (hm : m i = v::vs) (h : Runs (k := k) (pick v z o) (readTail d m i vs) s r) : Runs (.branch d i e z o) m (s+1) r := by obtain ⟨t,ht,et⟩ := h;exact ⟨_,by omega,.branchCons hm et⟩
end Runs
/-- Consume an unbounded bit stream. The store invariant may include arbitrary counters and scratch. -/
theorem scanFold {α : Type*} (i : Fin k) (z o : Cmd k) (S : List Bool → α → Mem k) (F : α → Bool → α) (B : ℕ) (hi : ∀ bs a, S bs a i = bs) (one : ∀ b bs a, Runs (pick b z o) (Function.update (S (b::bs) a) i bs) B (S bs (F a b))) (w : List Bool) (a : α) : Runs (.loop true i z o) (S w a) ((B+1)*w.length+1) (S [] (w.foldl F a)) := by
  induction w generalizing a with
  | nil => exact Runs.exactRun (Exec.loopNil (hi [] a))
  | cons b bs ih =>
    obtain ⟨n,hn,en⟩ := one b bs a
    obtain ⟨t,ht,et⟩ := ih (F a b)
    refine ⟨_,?_, Exec.loopCons (hi (b::bs) a) en et⟩
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
abbrev wr (m : Mem k) (i : Fin k) (bs : List Bool) := Function.update m i bs
abbrev clear (i : Fin k) : Cmd k := .loop true i .nop .nop
theorem clearRuns (i : Fin k) (m : Mem k) : Runs (clear i) m (2*(m i).length+1) (wr m i []) := by
  have h := scanFold (α := Unit) i .nop .nop (fun bs _ => wr m i bs) (fun _ _ => ()) 1 (by simp) (by intro b bs a; cases b <;> simpa [pick,wr,Function.update_idem] using Runs.exactRun (Exec.nop (wr m i bs))) (m i) ()
  simpa [wr,Function.update_eq_self] using h
abbrev transfer (i j : Fin k) : Cmd k := .loop true i (.push j false) (.push j true)
theorem transferRuns (i j : Fin k) (hij : i ≠ j) (m : Mem k) : Runs (transfer i j) m (2*(m i).length+1) (wr (wr m j ((m i).reverse ++ m j)) i []) := by
  let S := fun (bs a : List Bool) => wr (wr m j a) i bs
  have h := scanFold i (.push j false) (.push j true) S (fun a b => b::a) 1 (by simp [S,wr]) (by
    intro b bs a
    have H := Runs.exactRun (Exec.push (S bs a) j b)
    have hb : pick b (.push j false : Cmd k) (.push j true) = .push j b := by cases b <;> rfl
    rw [hb]; simpa [S,wr,Function.update_idem,Function.update_of_ne hij.symm, Function.update_comm hij] using H) (m i) (m j)
  have hf (w a : List Bool) : w.foldl (fun a b => b::a) a = w.reverse ++ a := by simp
  simpa [S,wr,Function.update_eq_self,hf] using h
end V7.Block
