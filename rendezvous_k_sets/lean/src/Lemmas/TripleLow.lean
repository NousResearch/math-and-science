import Lemmas.TripleRdv
namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]
/-- Compressing the heavy image plus at most one singleton forces a triple. -/
theorem rdv3_low_rank (A : DFA n α) (C : Finset (Fin n)) (hc : 3 ≤ C.card)
    (u : List α) (r : ℕ) (hr : (C.image (applyWord A u)).card = r) (hrm : r < C.card)
    (hpin : ∀ T ⊆ C.image (applyWord A u), 2 ≤ T.card → ∃ v : List α,
      v.length ≤ (C.card - T.card + 2).choose 2 ∧ (T.image (applyWord A v)).card < T.card) :
    ∃ L : ℕ, HasRendezvous A 3 L ∧ L ≤ u.length + (r + (if 2 * r = C.card then 2 else 1)).choose 2 := by
  classical
  let f := applyWord A u
  let I := C.image f
  let D (x : Fin n) := (C.filter (fun z => f z = x)).card
  have sub (x : Fin n) : D x ≤ (Finset.univ.filter (fun z => f z = x)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ C))
  by_cases early : ∃ x ∈ I, 3 ≤ D x
  · obtain ⟨x,_,hx⟩ := early; exact ⟨u.length,⟨u,x,le_rfl,hx.trans (sub x)⟩,by omega⟩
  push Not at early
  have pos (x : Fin n) (hx : x ∈ I) : 0 < D x := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
  let H := I.filter (fun x => 2 ≤ D x)
  have mass : C.card = I.card + H.card := by
    calc C.card = ∑ x ∈ I, D x := Finset.card_eq_sum_card_fiberwise (fun z hz => Finset.mem_image_of_mem f hz)
         _ = ∑ x ∈ I, (1 + if 2 ≤ D x then 1 else 0) := Finset.sum_congr rfl (fun x hx => by have := pos x hx; have := early x hx; split <;> omega)
         _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_boole, H]
  have iCard : I.card = r := hr
  have hi : H ⊆ I := Finset.filter_subset _ _
  let good (T : Finset (Fin n)) := ∀ x ∈ T, ∀ y ∈ T, x ≠ y → x ∈ H ∨ y ∈ H
  have chooseT : ∃ T ⊆ I, 2 ≤ T.card ∧ C.card - T.card + 2 ≤ r + (if 2 * r = C.card then 2 else 1) ∧ good T := by
    by_cases h : I ⊆ H
    · have eq := Finset.Subset.antisymm h hi
      have hh := congrArg Finset.card eq
      have hd : 2*r = C.card := by omega
      refine ⟨I,Finset.Subset.rfl,by omega,by simp [hd]; omega,?_⟩
      exact fun _ hx _ _ _ => Or.inl (h hx)
    · obtain ⟨s,hsi,hs⟩ := Finset.not_subset.mp h
      have hcard := Finset.card_insert_of_notMem hs
      have hpos : 0 < I.card := Finset.card_pos.mpr ⟨s,hsi⟩
      refine ⟨insert s H,Finset.insert_subset hsi hi,by omega,by split <;> omega,?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inr ((Finset.mem_insert.mp hy).resolve_left (Ne.symm hxy))
      · exact Or.inl hx
  obtain ⟨T,htI,ht,htBound,hgood⟩ := chooseT
  obtain ⟨v,hlen,drop⟩ := hpin T htI ht
  obtain ⟨x,hx,y,hy,hne,hv⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to drop (f := applyWord A v) (fun z hz => Finset.mem_image_of_mem _ hz)
  have himg (z : Fin n) (hz : z ∈ T) : z ∈ Finset.univ.image (applyWord A u) := Finset.image_mono _ (Finset.subset_univ C) (htI hz)
  have merge : HasRendezvous A 3 (u.length + v.length) := by
    rcases hgood x hx y hy hne with hh | hh
    · exact rdv3_of_double_and_image A _ _ x y hne ((Finset.mem_filter.mp hh).2.trans (sub x)) (himg y hy) hv
    · exact rdv3_of_double_and_image A _ _ y x hne.symm ((Finset.mem_filter.mp hh).2.trans (sub y)) (himg x hx) hv.symm
  exact ⟨_,merge,Nat.add_le_add_left (hlen.trans (Nat.choose_le_choose 2 htBound)) _⟩
end RendezvousKSets
