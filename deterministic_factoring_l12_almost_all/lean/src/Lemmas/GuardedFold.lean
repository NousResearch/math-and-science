import Lemmas.GuardedTargetData
namespace V7
variable {α β γ S : Type}
def guardedPost (N : ℕ) (X : Except ℕ α) (H : α → Prop) : Prop := match X with | .error d => 1<d ∧ d<N ∧ d∣N | .ok x => H x
 theorem guardedBind {N : ℕ} {X : Except ℕ α} {f : α → Except ℕ β} {H : α → Prop} {K : β → Prop} (hX : guardedPost N X H) (h : ∀ x, H x → guardedPost N (f x) K) : guardedPost N (X >>= f) K := by cases X with | ok x => exact h x hX | error d => exact hX
 theorem guardedFold {N : ℕ} (f : α → β → Except ℕ α) (upd : S → β → S) (R : S → α → Prop) (h : ∀ s a b, R s a → guardedPost N (f a b) (R (upd s b))) (ls : List β) (s : S) (a : α) (ha : R s a) : guardedPost N (ls.foldlM f a) (R (ls.foldl upd s)) := by
  induction ls generalizing s a with
  | nil => exact ha
  | cons b ls ih => rw [List.foldlM_cons,List.foldl_cons];exact guardedBind (h s a b ha) (fun a' h' => ih _ a' h')
 theorem guardedForAux {N : ℕ} (f : β → α → Except ℕ (ForInStep α)) (upd : S → β → S) (R : S → α → Prop) (h : ∀ s a b, R s a → guardedPost N (f b a) (fun t => ∃ a', t=.yield a' ∧ R (upd s b) a')) (ls : List β) (s : S) (a : α) (ha : R s a) : guardedPost N (forIn ls a f) (R (ls.foldl upd s)) := by
  induction ls generalizing s a with
  | nil => exact ha
  | cons b ls ih => rw [List.forIn_cons,List.foldl_cons];apply guardedBind (h s a b ha);rintro _ ⟨a',rfl,h'⟩;exact ih _ a' h'
 theorem guardedRepeat (ls : List β) (r m : ℕ) : ls.foldl (fun k _ => k*r) m = m*r^ls.length := by
  induction ls generalizing m with | nil => simp | cons x ls ih => simp only [List.foldl_cons,List.length_cons,ih,pow_succ];ring
 theorem guardedSchedule (ls : List ℕ) (n m : ℕ) : ls.foldl (fun k r => if r%2=1 then k*r^n else k) m = m*((ls.filter (fun r => r%2==1)).map (fun r => r^n)).prod := by
  induction ls generalizing m with
  | nil => simp
  | cons r rs ih => by_cases hr : r%2=1 <;> simp [hr,ih,Nat.mul_assoc]
end V7
