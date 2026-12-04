import Lemmas.AutomataCore

namespace RendezvousKSets

private abbrev jumpFiber {n : ℕ} (f : Fin n → Fin n) (y : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x => f x = y)

/-- Unless one bounded pair merge suffices, the word has exactly one triple fiber
and its remaining nonempty fibers are singletons. -/
private theorem jump_rank {n : ℕ} {α : Type} [Fintype α] (A : DFA n α) (hn : 5 ≤ n)
    (pair : ∀ x y : Fin n, ∃ w : List α, w.length ≤ n.choose 2 ∧ applyWord A w x = applyWord A w y)
    (w : List α) (q : Fin n) (hq3 : 3 ≤ (jumpFiber (applyWord A w) q).card) :
    HasRendezvous A 5 (w.length + n.choose 2) ∨
    (Finset.univ.image (applyWord A w)).card + 2 = n := by
  classical
  by_cases win : HasRendezvous A 5 (w.length + n.choose 2)
  · exact Or.inl win
  right
  let f := applyWord A w
  let S := Finset.univ.image f
  let c := fun r => (jumpFiber f r).card
  change 3 ≤ c q at hq3
  change S.card + 2 = n
  have hq4 : c q ≤ 4 := by
    by_contra! h
    exact win ⟨w, q, by omega, h⟩
  have both (r : Fin n) (hr : r ≠ q) : c q + c r ≤ 4 := by
    by_contra! h
    obtain ⟨v, hv, heq⟩ := pair q r
    have hd : Disjoint (jumpFiber f q) (jumpFiber f r) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      exact hr ((Finset.mem_filter.mp hy).2.symm.trans (Finset.mem_filter.mp hx).2)
    have hs : jumpFiber f q ∪ jumpFiber f r ⊆ jumpFiber (applyWord A (w ++ v)) (applyWord A v q) := by
      intro x hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [applyWord_append]
      rcases Finset.mem_union.mp hx with hx | hx
      · exact congrArg (applyWord A v) (Finset.mem_filter.mp hx).2
      · exact (congrArg (applyWord A v) (Finset.mem_filter.mp hx).2).trans heq.symm
    apply win
    refine ⟨w ++ v, applyWord A v q, by simp only [List.length_append]; omega, ?_⟩
    have hcard := Finset.card_le_card hs
    rw [Finset.card_union_of_disjoint hd] at hcard
    exact (Nat.succ_le_of_lt h).trans hcard
  have mempos (r : Fin n) : r ∈ S ↔ 0 < c r := by
    constructor
    · intro hr
      obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hr
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    · intro h
      obtain ⟨x, hx⟩ := Finset.card_pos.mp h
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
  have hqS : q ∈ S := (mempos q).mpr (by omega)
  have hrest (r : Fin n) (hr : r ∈ S.erase q) : c r = 1 := by
    obtain ⟨hne, hrs⟩ := Finset.mem_erase.mp hr
    have := both r hne
    have := (mempos r).mp hrs
    omega
  have hsum : ∑ r ∈ S, c r = n := by
    simpa [S, c, jumpFiber] using (Finset.card_eq_sum_card_image f (Finset.univ : Finset (Fin n))).symm
  have hsumRest : ∑ r ∈ S.erase q, c r = (S.erase q).card := by
    calc
      _ = ∑ _r ∈ S.erase q, 1 := Finset.sum_congr rfl hrest
      _ = _ := by simp
  have hsplit := Finset.sum_erase_add S c hqS
  rw [hsumRest, hsum] at hsplit
  have hex : (S.erase q).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r, hr⟩ := hex
  have := hrest r hr
  have := both r (Finset.mem_erase.mp hr).1
  have := Finset.card_erase_of_mem hqS
  have := Finset.card_pos.mpr (show S.Nonempty from ⟨q, hqS⟩)
  omega

private theorem jump_weaken {n : ℕ} {α : Type} [Fintype α] {A : DFA n α} {k a b : ℕ}
    (h : HasRendezvous A k a) (hle : a ≤ b) : HasRendezvous A k b := by
  obtain ⟨w,q,hw,hq⟩ := h
  exact ⟨w,q,hw.trans hle,hq⟩

theorem jump_of_compression {n : ℕ} {α : Type} [Fintype α] (A : DFA n α) (hn : 5 ≤ n)
    (pair : ∀ x y : Fin n, ∃ w : List α, w.length ≤ n.choose 2 ∧ applyWord A w x = applyWord A w y)
    (compress : ∀ S : Finset (Fin n), 2 ≤ S.card → ∃ w : List α, w.length ≤ (n-S.card+2).choose 2 ∧ (S.image (applyWord A w)).card < S.card)
    (L : ℕ) (h3 : HasRendezvous A 3 L) : HasRendezvous A 5 (L+n.choose 2+6) := by
  classical
  obtain ⟨w, q, hw, hq⟩ := h3
  rcases jump_rank A hn pair w q hq with hwin | hsize
  · exact jump_weaken hwin (by omega)
  let S := Finset.univ.image (applyWord A w)
  change S.card + 2 = n at hsize
  obtain ⟨v, hv, hdrop⟩ := compress S (by omega)
  rw [show n-S.card+2 = 4 by omega] at hv
  change v.length ≤ 6 at hv
  have hs : jumpFiber (applyWord A w) q ⊆ jumpFiber (applyWord A (w ++ v)) (applyWord A v q) := by
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [applyWord_append]
    exact congrArg (applyWord A v) (Finset.mem_filter.mp hx).2
  rcases jump_rank A hn pair (w ++ v) (applyWord A v q) (hq.trans (Finset.card_le_card hs)) with hwin | hsize'
  · apply jump_weaken hwin
    simp only [List.length_append]
    omega
  · have himg : Finset.univ.image (applyWord A (w ++ v)) = S.image (applyWord A v) := by
      simp only [S, Finset.image_image]
      exact congrArg (fun g : Fin n → Fin n => Finset.univ.image g) (funext (applyWord_append A w v))
    rw [himg] at hsize'
    omega

end RendezvousKSets
