import Lemmas.AutomataCore

namespace RendezvousKSets

/-- Prefix images and a pair merged by a shortest compressing word give a skew two-family certificate. -/
theorem shortest_word_skew_certificate {n : ℕ} {α : Type} [Fintype α]
    (A : DFA n α) (S : Finset (Fin n)) (w : List α)
    (hw : (S.image (applyWord A w)).card < S.card)
    (hmin : ∀ u : List α, (S.image (applyWord A u)).card < S.card → w.length ≤ u.length) :
    ∃ (x y : Fin w.length → Fin n) (B : Fin w.length → Finset (Fin n)),
      (∀ i, (B i).card = n - S.card) ∧
      (∀ i, x i ≠ y i ∧ x i ∉ B i ∧ y i ∉ B i) ∧
      (∀ i j, i < j → x j ∈ B i ∨ y j ∈ B i) := by
  classical
  obtain ⟨p, hp, q, hq, hpq, hmerge⟩ := Finset.exists_ne_map_eq_of_card_image_lt hw
  have short (u : List α) (hu : u.length < w.length) :
      (S.image (applyWord A u)).card = S.card := by
    apply le_antisymm Finset.card_image_le
    exact le_of_not_gt (fun h => (Nat.not_le_of_lt hu) (hmin u h))
  let f (i : Fin w.length) := applyWord A (w.take i.val)
  let T (i : Fin w.length) := S.image (f i)
  let x (i : Fin w.length) := f i p
  let y (i : Fin w.length) := f i q
  have hcard (i : Fin w.length) : (T i).card = S.card :=
    short _ (by simpa only [List.length_take, min_eq_left i.isLt.le] using i.isLt)
  have hdiff (i : Fin w.length) : x i ≠ y i :=
    fun e => hpq ((Finset.card_image_iff.mp (hcard i)) hp hq e)
  have hsuf (j : Fin w.length) : applyWord A (w.drop j.val) (x j) = applyWord A (w.drop j.val) (y j) := by
    simpa only [x, y, f, ← applyWord_append, List.take_append_drop] using hmerge
  refine ⟨x, y, fun i => (T i)ᶜ, ?_, ?_, ?_⟩
  · intro i
    rw [Finset.card_compl, Fintype.card_fin, hcard]
  · intro i
    refine ⟨hdiff i, ?_, ?_⟩
    · exact fun h => (Finset.mem_compl.mp h) (Finset.mem_image_of_mem (f i) hp)
    · exact fun h => (Finset.mem_compl.mp h) (Finset.mem_image_of_mem (f i) hq)
  · intro i j hij
    by_cases hx : x j ∈ T i
    · right
      apply Finset.mem_compl.mpr
      intro hy
      obtain ⟨a, ha, hea⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, heb⟩ := Finset.mem_image.mp hy
      have hlen : (w.take i.val ++ w.drop j.val).length < w.length := by
        simp only [List.length_append, List.length_take, List.length_drop, min_eq_left i.isLt.le]
        have hij' : i.val < j.val := hij
        have hj := j.isLt
        omega
      have hinj := Finset.card_image_iff.mp (short _ hlen)
      have hab : a = b := by
        apply hinj ha hb
        rw [applyWord_append, applyWord_append]
        change applyWord A (w.drop j.val) (f i a) = applyWord A (w.drop j.val) (f i b)
        simpa only [hea, heb] using hsuf j
      exact hdiff j (hea.symm.trans ((congrArg (f i) hab).trans heb))
    · exact Or.inl (Finset.mem_compl.mpr hx)

/-- Frankl–Pin compression, assuming only the independent skew two-family inequality. -/
theorem compress_of_skew {n : ℕ} {α : Type} [Fintype α] (A : DFA n α)
    (h : IsSynchronizing A) (S : Finset (Fin n)) (hS : 2 ≤ S.card)
    (skew : ∀ {b m : ℕ} (x y : Fin m → Fin n) (B : Fin m → Finset (Fin n)),
      (∀ i, (B i).card = b) → (∀ i, x i ≠ y i ∧ x i ∉ B i ∧ y i ∉ B i) →
      (∀ i j, i < j → x j ∈ B i ∨ y j ∈ B i) → m ≤ (b+2).choose 2) :
    ∃ w : List α, w.length ≤ (n-S.card+2).choose 2 ∧
      (S.image (applyWord A w)).card < S.card := by
  classical
  obtain ⟨r, q, hr⟩ := h
  have hrank : (S.image (applyWord A r)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hb
    exact (hr u).trans (hr v).symm
  have hex : ∃ l : ℕ, ∃ w : List α, w.length = l ∧ (S.image (applyWord A w)).card < S.card :=
    ⟨r.length, r, rfl, by omega⟩
  obtain ⟨w, hwL, hw⟩ := Nat.find_spec hex
  have hmin (u : List α) (hu : (S.image (applyWord A u)).card < S.card) : w.length ≤ u.length := by
    rw [hwL]
    exact Nat.find_min' hex ⟨u, rfl, hu⟩
  obtain ⟨x, y, B, hc, hd, ht⟩ := shortest_word_skew_certificate A S w hw hmin
  exact ⟨w, skew x y B hc hd ht, hw⟩

end RendezvousKSets
