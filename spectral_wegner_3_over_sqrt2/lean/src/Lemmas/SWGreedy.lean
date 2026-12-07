import Lemmas.SWBase

open SpectralWegner3Sqrt2

private theorem swGreedy_insert {n c : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Fin n)) (v : Fin n) (hv : v ∉ T) (ht : swOn G T c)
    (hN : ∀ x ∈ T, ∀ y ∈ T, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y)
    (hb : ∀ C, IsCliqueIn G C → C.card ≤ c) : swOn G (insert v T) c := by
  classical
  obtain ⟨f, hf⟩ := ht
  let N := T.filter (G.Adj v)
  have hmem {x : Fin n} : x ∈ N ↔ x ∈ T ∧ G.Adj v x := Finset.mem_filter
  have hcl : IsCliqueIn G (insert v N) := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · exact (hmem.mp hy).2
    · rcases Finset.mem_insert.mp hy with rfl | hy
      · exact (hmem.mp hx).2.symm
      · exact hN x (hmem.mp hx).1 y (hmem.mp hy).1 (hmem.mp hx).2 (hmem.mp hy).2 hxy
  have hvN : v ∉ N := fun h => hv (hmem.mp h).1
  have hcard := hb _ hcl
  rw [Finset.card_insert_of_notMem hvN] at hcard
  let col : ↥N → Fin c := fun x => f ⟨x.val, (hmem.mp x.property).1⟩
  let U := N.attach.image col
  have hu : U.card ≤ N.card := by simpa [U] using (Finset.card_image_le (s := N.attach) (f := col))
  have hlt : U.card < (Finset.univ : Finset (Fin c)).card := by simpa using (by omega : U.card < c)
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hfresh (x : Fin n) (hx : x ∈ T) (he : G.Adj v x) : f ⟨x, hx⟩ ≠ a := by
    intro eq
    apply ha
    let z : ↥N := ⟨x, hmem.mpr ⟨hx, he⟩⟩
    exact Finset.mem_image.mpr ⟨z, Finset.mem_attach _ _, eq⟩
  refine ⟨fun x => if h : x.val ∈ T then f ⟨x.val, h⟩ else a, ?_⟩
  intro x y he
  by_cases hx : x.val ∈ T <;> by_cases hy : y.val ∈ T
  · simpa only [dite_eq_left hx, dite_eq_left hy] using (hf ⟨x.val, hx⟩ ⟨y.val, hy⟩ he)
  · have ey : y.val = v := (Finset.mem_insert.mp y.property).resolve_right hy
    have hed : G.Adj v x.val := (congrArg (fun z => G.Adj z x.val) ey).mp he.symm
    simpa only [dite_eq_left hx, dite_eq_right hy] using (hfresh x.val hx hed)
  · have ex : x.val = v := (Finset.mem_insert.mp x.property).resolve_right hx
    have hed : G.Adj v y.val := (congrArg (fun z => G.Adj z y.val) ex).mp he
    simpa only [dite_eq_right hx, dite_eq_left hy] using (hfresh y.val hy hed).symm
  · have ex : x.val = v := (Finset.mem_insert.mp x.property).resolve_right hx
    have ey : y.val = v := (Finset.mem_insert.mp y.property).resolve_right hy
    exact (G.irrefl (by simpa only [ex, ey] using he)).elim

theorem swGreedy {n c : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : Fin n → ℕ) (hc : swOn G S c) (hl : swLater G S d) (hb : ∀ C, SpectralWegner3Sqrt2.IsCliqueIn G C → C.card ≤ c) : SpectralWegner3Sqrt2.HasProperColoring G c := by
  classical
  have grow : ∀ (m : ℕ) (T : Finset (Fin n)), n - T.card = m → S ⊆ T →
      (∀ x ∈ T, ∀ y ∉ T, x ∈ S ∨ d x ≤ d y) → swOn G T c → HasProperColoring G c := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro T hm hST hlow ht
      by_cases hall : ∀ x, x ∈ T
      · obtain ⟨f, hf⟩ := ht
        exact ⟨fun x => f ⟨x, hall x⟩, fun x y h => hf ⟨x, hall x⟩ ⟨y, hall y⟩ h⟩
      · push Not at hall
        obtain ⟨w, hw⟩ := hall
        obtain ⟨v, hvc, hmin⟩ := Tᶜ.exists_min_image d ⟨w, Finset.mem_compl.mpr hw⟩
        have hv : v ∉ T := Finset.mem_compl.mp hvc
        have hvS : v ∉ S := fun h => hv (hST h)
        have hN : ∀ x ∈ T, ∀ y ∈ T, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y := by
          intro x hx y hy hxv hyv hxy
          exact hl v hvS x y hxv hyv (hlow x hx v hv) (hlow y hy v hv) hxy
        have hsize : T.card < n := by simpa using Finset.card_lt_univ_of_notMem hv
        have hlt : n - (insert v T).card < m := by rw [Finset.card_insert_of_notMem hv]; omega
        refine ih _ hlt (insert v T) rfl (fun x hx => Finset.mem_insert_of_mem (hST hx)) ?_ (swGreedy_insert G T v hv ht hN hb)
        intro x hx y hy
        have hyT : y ∉ T := fun h => hy (Finset.mem_insert_of_mem h)
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Or.inr (hmin y (Finset.mem_compl.mpr hyT))
        · exact hlow x hx y hyT
  exact grow _ S rfl (fun _ hx => hx) (fun _ hx _ _ => Or.inl hx) hc
