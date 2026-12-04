import Lemmas.AutomataCore

namespace RendezvousKSets

theorem pair_merge_bound {n : ℕ} {α : Type} [Fintype α] (A : DFA n α) (h : IsSynchronizing A) (x y : Fin n) : ∃ w : List α, w.length ≤ n.choose 2 ∧ applyWord A w x = applyWord A w y := by
  classical
  obtain ⟨reset, q, hreset⟩ := h
  have existsLen : ∃ l : ℕ, ∃ v : List α, v.length = l ∧ applyWord A v x = applyWord A v y :=
    ⟨reset.length, reset, rfl, (hreset x).trans (hreset y).symm⟩
  obtain ⟨w, hw, hmerge⟩ := Nat.find_spec existsLen
  have shortest (v : List α) (hv : applyWord A v x = applyWord A v y) : w.length ≤ v.length :=
    hw ▸ Nat.find_min' existsLen ⟨v, rfl, hv⟩
  let X (i : ℕ) := applyWord A (w.take i) x
  let Y (i : ℕ) := applyWord A (w.take i) y
  have distinct (i : Fin w.length) : X i ≠ Y i := by
    intro e
    have hb := shortest (w.take i) e
    simp only [List.length_take, min_eq_left i.isLt.le] at hb
    exact (Nat.not_le_of_lt i.isLt) hb
  let pairs := (Finset.univ : Finset (Fin n)).powersetCard 2
  let f (i : Fin w.length) : ↥pairs := ⟨{X i, Y i}, Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, Finset.card_pair (distinct i)⟩⟩
  have noRepeat (i j : Fin w.length) (hij : i < j) : f i ≠ f j := by
    intro e
    have es : ({X i, Y i} : Set (Fin n)) = {X j, Y j} := by
      simpa only [f, Finset.coe_pair] using congrArg (fun p : ↥pairs => (p.val : Set (Fin n))) e
    have tailMerge : applyWord A (w.drop j) (X j) = applyWord A (w.drop j) (Y j) := by
      simpa only [X, Y, ← applyWord_append, List.take_append_drop] using hmerge
    have shorterMerge : applyWord A (w.take i ++ w.drop j) x = applyWord A (w.take i ++ w.drop j) y := by
      simp only [applyWord_append]
      change applyWord A (w.drop j) (X i) = applyWord A (w.drop j) (Y i)
      rcases Set.pair_eq_pair_iff.mp es with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
      · simpa only [e₁, e₂] using tailMerge
      · simpa only [e₁, e₂] using tailMerge.symm
    have hb := shortest _ shorterMerge
    simp only [List.length_append, List.length_take, min_eq_left i.isLt.le, List.length_drop] at hb
    have ltij : i.val < j.val := hij
    have ltj := j.isLt
    omega
  have hinj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (noRepeat i j hij e).elim
    · exact hij
    · exact (noRepeat j i hij e.symm).elim
  refine ⟨w, ?_, hmerge⟩
  simpa only [pairs, Fintype.card_fin, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ] using Fintype.card_le_of_injective f hinj

end RendezvousKSets
