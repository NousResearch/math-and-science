import Mathlib
namespace V7
inductive Op (k q : ℕ) where
  | halt
  | push (i : Fin k) (v : Bool) (next : Fin q)
  | pop (i : Fin k) (empty zero one : Fin q)
  | peek (i : Fin k) (empty zero one : Fin q)
structure StackProg where
  k : ℕ
  q : ℕ
  hk : 0 < k
  hq : 0 < q
  op : Fin q → Op k q
abbrev Store (P : StackProg) := Fin P.k → List Bool
def stackStep (P : StackProg) (c : Fin P.q × Store P) : Option (Fin P.q × Store P) :=
  match P.op c.1 with
  | .halt => none
  | .push i v n => some (n, Function.update c.2 i (v :: c.2 i))
  | .pop i e z o => match c.2 i with | [] => some (e,c.2) | x::xs => some (if x then o else z,Function.update c.2 i xs)
  | .peek i e z o => some (match c.2 i with | [] => e | x::_ => if x then o else z,c.2)
def advances {α : Type*} (f : α → Option α) : ℕ → α → α → Prop
  | 0,c,d => c=d
  | s+1,c,d => ∃ c', f c = some c' ∧ advances f s c' d
def stackOutputs (P : StackProg) (N s d : ℕ) : Prop := ∃ c : Fin P.q × Store P, advances (stackStep P) s (⟨0,P.hq⟩,fun i => if i.val=0 then N.bits else []) c ∧ stackStep P c = none ∧ c.2 ⟨0,P.hk⟩ = d.bits
theorem advanceAppend {α : Type*} {f : α → Option α} {n m c d e} (a : advances f n c d) (b : advances f m d e) : advances f (n+m) c e := by
  induction n generalizing c with
  | zero => change c=d at a; simpa [a] using b
  | succ n ih => obtain ⟨v,hv,hr⟩ := a; rw [Nat.succ_add]; exact ⟨v,hv,ih hr⟩
theorem advanceSim {α β : Type*} {f : α → Option α} {g : β → Option β} (j : α → β) (step : ∀ c d, f c = some d → g (j c) = some (j d)) (n) (c d : α) (h : advances f n c d) : advances g n (j c) (j d) := by
  induction n generalizing c with
  | zero => exact congrArg j h
  | succ n ih => obtain ⟨v,hv,hr⟩ := h; exact ⟨_,step _ _ hv,ih _ hr⟩
end V7
