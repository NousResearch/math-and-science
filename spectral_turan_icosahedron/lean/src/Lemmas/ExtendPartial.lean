import Lemmas.IcoBase
open scoped Classical
open SpectralTuranIcosahedron

theorem icoExtendPartial {n d : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin 12)) (f₀ : Fin 12 → Fin n) (ok : Fin 12 → Fin n → Prop) (pool : Fin 12 → Finset (Fin n))
    (hseed : ∀ i ∈ S, ok i (f₀ i)) (hinj : Set.InjOn f₀ S) (hedge : ∀ i ∈ S, ∀ j ∈ S, icosahedronGraph.Adj i j → G.Adj (f₀ i) (f₀ j))
    (hpool : ∀ i ∉ S, ∀ v ∈ pool i, ok i v) (hbig : ∀ i ∉ S, 12*(d+1) < (pool i).card)
    (hmiss : ∀ i ∉ S, ∀ j, icosahedronGraph.Adj j i → ∀ v, ok j v → ((pool i).filter (fun w => ¬G.Adj v w)).card ≤ d) : ∃ f : Fin 12 ↪ Fin n, (∀ i ∈ S, f i = f₀ i) ∧ (∀ i, ok i (f i)) ∧ ∀ i j, icosahedronGraph.Adj i j → G.Adj (f i) (f j) := by
  let Good (T : Finset (Fin 12)) := ∃ f : Fin 12 → Fin n, (∀ i ∈ S, f i = f₀ i) ∧ (∀ i ∈ T, ok i (f i)) ∧ Set.InjOn f T ∧ ∀ i ∈ T, ∀ j ∈ T, icosahedronGraph.Adj i j → G.Adj (f i) (f j)
  have step {T : Finset (Fin 12)} {i : Fin 12} (hST : S ⊆ T) (hi : i ∉ T) (h : Good T) : Good (insert i T) := by
    obtain ⟨f, hfix, he, hj, hG⟩ := h
    have hiS : i ∉ S := fun hs => hi (hST hs)
    let bad (j : Fin 12) := insert (f j) (if icosahedronGraph.Adj j i then (pool i).filter (fun w => ¬G.Adj (f j) w) else ∅)
    have hb (j : Fin 12) (hj : j ∈ T) : (bad j).card ≤ d+1 := by
      apply (Finset.card_insert_le _ _).trans
      apply Nat.add_le_add_right
      split_ifs with hh
      · exact hmiss _ hiS _ hh _ (he _ hj)
      · simp
    have hu := Finset.card_biUnion_le_card_mul T bad (d+1) hb
    have ht : T.card ≤ 12 := by simpa using T.card_le_univ
    have hlt : (T.biUnion bad).card < (pool i).card := lt_of_le_of_lt (hu.trans (Nat.mul_le_mul_right _ ht)) (hbig _ hiS)
    obtain ⟨w, hw, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have havoid (j : Fin 12) (hjt : j ∈ T) : w ∉ bad j := fun hn => hnot (Finset.mem_biUnion.mpr ⟨j,hjt,hn⟩)
    have hne (j : Fin 12) (hjt : j ∈ T) : w ≠ f j := fun hh => havoid j hjt (hh ▸ Finset.mem_insert_self _ _)
    have hadj (j : Fin 12) (hjt : j ∈ T) (hji : icosahedronGraph.Adj j i) : G.Adj (f j) w := by
      by_contra hn
      exact havoid j hjt (Finset.mem_insert_of_mem (by simp only [ite_eq_left hji]; exact Finset.mem_filter.mpr ⟨hw, hn⟩))
    let f' := Function.update f i w
    have old {j : Fin 12} (hj : j ∈ T) : f' j = f j := Function.update_of_ne (show j ≠ i by intro e; exact hi (e ▸ hj)) _ _
    have newval : f' i = w := Function.update_self ..
    refine ⟨f', fun j hj => (old (hST hj)).trans (hfix j hj), ?_, ?_, ?_⟩
    · intro j hjt
      rcases Finset.mem_insert.mp hjt with rfl | hjt
      · rw [newval]; exact hpool _ hiS _ hw
      · rw [old hjt]; exact he _ hjt
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxt <;> rcases Finset.mem_insert.mp hy with rfl | hyt
      · rfl
      · exact False.elim (hne _ hyt (newval.symm.trans (hxy.trans (old hyt))))
      · exact False.elim (hne _ hxt (newval.symm.trans (hxy.symm.trans (old hxt))))
      · exact hj hxt hyt ((old hxt).symm.trans (hxy.trans (old hyt)))
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hxt <;> rcases Finset.mem_insert.mp hy with rfl | hyt
      · exact (icosahedronGraph.loopless.irrefl _ hxy).elim
      · simpa only [newval, old hyt] using (hadj _ hyt hxy.symm).symm
      · simpa only [newval, old hxt] using hadj _ hxt hxy
      · simpa only [old hxt, old hyt] using hG _ hxt _ hyt hxy
  have allgood (T : Finset (Fin 12)) : Good (T ∪ S) := by
    induction T using Finset.induction_on with
    | empty => simpa [Good] using (show Good S from ⟨f₀, fun _ _ => rfl, hseed, hinj, hedge⟩)
    | @insert i T hi ih =>
      rw [Finset.insert_union]
      by_cases hh : i ∈ T ∪ S
      · rwa [Finset.insert_eq_of_mem hh]
      · exact step Finset.subset_union_right hh ih
  have hg : Good Finset.univ := by simpa only [Finset.union_eq_left.mpr (Finset.subset_univ S)] using allgood Finset.univ
  obtain ⟨f,hfix,hok,hin,hg⟩ := hg
  exact ⟨⟨f, fun i j he => hin (Finset.mem_univ i) (Finset.mem_univ j) he⟩, hfix, fun i => hok _ (Finset.mem_univ i), fun i j => hg i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
