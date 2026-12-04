import Lemmas.PartOne
namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]

theorem word_mem_closed (A : DFA n α) (C : Finset (Fin n)) (hc : ∀ a x, x ∈ C → A.step a x ∈ C) (w : List α) {x : Fin n} (hx : x ∈ C) : applyWord A w x ∈ C := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (hc a x hx)

private theorem short_visit (A : DFA n α) (x : Fin n) (D : Finset (Fin n)) (P : Fin n → Prop) (h : ∃ w, P (applyWord A w x)) (hD : ∀ u, ¬ P (applyWord A u x) → applyWord A u x ∈ D) : ∃ w, w.length ≤ D.card ∧ P (applyWord A w x) := by
  classical
  obtain ⟨v,hv⟩ := h
  have hex : ∃ k : ℕ, ∃ w : List α, w.length = k ∧ P (applyWord A w x) := ⟨_,v,rfl,hv⟩
  obtain ⟨w, hw, hp⟩ := Nat.find_spec hex
  have shortest (s : List α) (hs : P (applyWord A s x)) : w.length ≤ s.length := hw ▸ Nat.find_min' hex ⟨s,rfl,hs⟩
  let f (i : Fin w.length) := applyWord A (w.take i) x
  have hf (i : Fin w.length) : f i ∈ D := by
    apply hD; intro hi
    have H := shortest _ hi
    simp only [List.length_take,min_eq_left i.isLt.le] at H
    exact (Nat.not_le_of_lt i.isLt) H
  have distinct (i j : Fin w.length) (hij : i < j) : f i ≠ f j := by
    intro eq
    have hj : P (applyWord A (w.drop j) (f j)) := by simpa only [f, ← applyWord_append, List.take_append_drop] using hp
    have hi : P (applyWord A (w.take i ++ w.drop j) x) := by
      rw [applyWord_append]; change P (applyWord A (w.drop j) (f i)); rwa [eq]
    have H := shortest _ hi
    simp only [List.length_append, List.length_take,min_eq_left i.isLt.le,List.length_drop] at H
    have h₁ : i.val < j.val := hij
    have h₂ := j.isLt
    omega
  let F (i : Fin w.length) : D := ⟨f i,hf i⟩
  have inj : Function.Injective F := by
    intro i j e
    have e' : f i = f j := congrArg Subtype.val e
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (distinct i j lt e').elim
    · exact eq
    · exact (distinct j i gt e'.symm).elim
  exact ⟨w, by simpa using Fintype.card_le_of_injective F inj,hp⟩

theorem sink_component (A : DFA n α) (hs : IsSynchronizing A) : ∃ C : Finset (Fin n), C.Nonempty ∧ (∀ a x, x ∈ C → A.step a x ∈ C) ∧ (∀ x ∈ C, ∀ y ∈ C, ∃ w : List α, w.length < C.card ∧ applyWord A w x = y) ∧ (∀ x, ∃ w : List α, w.length ≤ n-C.card ∧ applyWord A w x ∈ C) := by
  classical
  obtain ⟨reset,p,hr⟩ := hs
  let C := Finset.univ.filter (fun y => ∃ w : List α, applyWord A w p = y)
  have mem (y : Fin n) : y ∈ C ↔ ∃ w : List α, applyWord A w p = y := by simp [C]
  have hp := (mem p).2 ⟨[],rfl⟩
  have closed (a : α) (x : Fin n) (hx : x ∈ C) : A.step a x ∈ C := by
    obtain ⟨w,hw⟩ := (mem x).1 hx
    exact (mem _).2 ⟨w++[a],by rw [applyWord_append,hw]; rfl⟩
  refine ⟨C,⟨p,hp⟩,closed,?_,?_⟩
  · intro x hx y hy
    obtain ⟨v,hv⟩ := (mem y).1 hy
    have hit : ∃ w, applyWord A w x = y := ⟨reset++v,by rw [applyWord_append,hr,hv]⟩
    obtain ⟨w,hw,hy'⟩ := short_visit A x (C.erase y) (· = y) hit (fun u hu => Finset.mem_erase.mpr ⟨hu, word_mem_closed A C closed u hx⟩)
    exact ⟨w,hw.trans_lt (Finset.card_erase_lt_of_mem hy),hy'⟩
  · intro x
    have hit : ∃ w, applyWord A w x ∈ C := ⟨reset,hr x ▸ hp⟩
    obtain ⟨w,hw,hc⟩ := short_visit A x Cᶜ (· ∈ C) hit (fun _ hu => Finset.mem_compl.mpr hu)
    exact ⟨w, by simpa only [Finset.card_compl, Fintype.card_fin] using hw, hc⟩
end RendezvousKSets
