import Lemmas.StackGuardSearch
namespace V7.SL.Ctrl
/-- Ordered fixed-fuel iteration. The cursor continues even when the answer is latched. -/
theorem iterateFirst {α : Type*} (step : α → α) (cursor : α → ℕ) (answer : α → Option ℕ)
    (P : α → Prop) (f : ℕ → Option ℕ)
    (one : ∀ v, P v → P (step v) ∧ cursor (step v) = cursor v + 1 ∧ answer (step v) = (answer v).or (f (cursor v)))
    (m : ℕ) (v : α) (hv : P v) : P (step^[m] v) ∧ cursor (step^[m] v) = cursor v + m ∧
      answer (step^[m] v) = (answer v).or (V7.firstIndex (cursor v) m f) := by
  induction m generalizing v with
  | zero => simp [V7.firstIndex, hv]
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    obtain ⟨p,c,a⟩ := one v hv
    obtain ⟨p',c',a'⟩ := ih (step v) p
    refine ⟨p', by omega, ?_⟩
    rw [a', a, c, Option.or_assoc]
    congr 1
    simp only [V7.firstIndex, List.range'_succ,List.findSome?_cons]
    cases f (cursor v) <;> rfl
end V7.SL.Ctrl
