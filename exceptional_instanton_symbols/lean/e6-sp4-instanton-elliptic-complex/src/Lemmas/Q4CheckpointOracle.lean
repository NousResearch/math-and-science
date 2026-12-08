import Lemmas.ThreeEC
namespace E6Sp4InstantonComplex.Q4Checkpoint
open ThreeEC
abbrev Act := Option (ℕ × Row)
def commit (t : Tab) : Act → Tab
  | none => t
  | some (k,q) => t.insert k q
/-- Failure, success without insertion, or the exact new binding. -/
def action (read : ℕ → Option Row) : ℕ → Row → Option Act
  | 0,_ => none
  | _+1,[] => some none
  | f+1,(k,v)::rs => match read k with
    | none => some (some (k,(k,v)::rs))
    | some q => let u := q.head!.2; let g : ℤ := Int.gcd u v; let c := u/g
                if c=0 then none else action read f (addS (-(v/g)) q (addS c ((k,v)::rs) []))
/-- The static inverse birth index need not be trusted, even on absent keys. -/
def view (birth : ℕ → ℕ) (A : ℕ → Act) (i k : ℕ) : Option Row :=
  if birth k < i then match A (birth k) with
    | none => none
    | some (j,q) => if j=k then some q else none
  else none
def rowGood (k : ℕ) (r : Row) : Bool := decide (val r k ≠ 0) && r.all (fun p => decide (k ≤ p.1))
def valid (birth : ℕ → ℕ) (i : ℕ) : Act → Bool
  | none => true
  | some (k,q) => decide (birth k=i) && rowGood k q
def rowCheck (f : ℕ) (birth : ℕ → ℕ) (A : ℕ → Act) (i : ℕ) (r : Row) : Bool :=
  (action (view birth A i) f (addS 1 r []) == some (A i)) && valid birth i (A i)
theorem red_oracle (t : Tab) (read : ℕ → Option Row) (h : ∀ k, t[k]? = read k) (f : ℕ) (r : Row) :
    red t f r = (action read f r).map (commit t) := by
  induction f generalizing r with
  | zero => rfl
  | succ f ih =>
    cases r with
    | nil => rfl
    | cons p rs =>
      obtain ⟨k,v⟩ := p
      cases e : read k with
      | none => simp [red,action,h k,e,commit]
      | some q =>
        simp only [red,action,h k,e]
        split <;> first | rfl | apply ih
theorem next_view (birth : ℕ → ℕ) (A : ℕ → Act) (i : ℕ) (t : Tab)
    (h : ∀ k, t[k]? = view birth A i k) (hv : valid birth i (A i) = true) (k : ℕ) :
    (commit t (A i))[k]? = view birth A (i+1) k := by
  cases e : A i with
  | none =>
    rw [commit,h]
    by_cases hki : birth k = i
    · simp [view,hki,e]
    · have hlt : birth k < i+1 ↔ birth k < i := by omega
      simp [view,hlt]
  | some p =>
    obtain ⟨j,q⟩ := p
    have hj : birth j = i := of_decide_eq_true (Bool.and_eq_true_iff.mp (by simpa only [e,valid] using hv)).1
    by_cases he : j=k
    · subst k; simp [commit,view,hj,e]
    · simp only [commit,Std.TreeMap.getElem?_insert,compare_eq_iff_eq,he,ite_false,h]
      by_cases hki : birth k = i
      · simp [view,hki,e,he]
      · have hlt : birth k < i+1 ↔ birth k < i := by omega
        simp [view,hlt]
end E6Sp4InstantonComplex.Q4Checkpoint
