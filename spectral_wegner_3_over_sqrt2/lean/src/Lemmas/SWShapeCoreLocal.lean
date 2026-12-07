import Lemmas.SWShapeThin
open SimpleGraph
open scoped Classical

theorem swShapeCoreLocal {n : ℕ} {G : SimpleGraph (Fin n)} (thin : SWShapeThin G) {V : Type} [Fintype V] (f : V ↪ Fin n) (two : ∀ i, ∃ a b, G.Adj (f i) (f a) ∧ G.Adj (f i) (f b) ∧ a ≠ b) (i a b c : V) (ha : G.Adj (f i) (f a)) (hb : G.Adj (f i) (f b)) (hc : G.Adj (f i) (f c)) (ab : a≠b) (ac : a≠c) (bc : b≠c) : False := by
  let H := G.comap f
  let C := H.connectedComponentMk i
  let _ : Fintype C := Fintype.ofFinite _
  let e := (Fintype.equivFin C).symm
  let W := C.toSimpleGraph.comap e
  let iso := Iso.comap e C.toSimpleGraph
  let em : Fin (Fintype.card C) ↪ Fin n := (e.toEmbedding.trans (Function.Embedding.subtype _)).trans f
  let copy : W.Copy G := ⟨⟨em,fun h => h⟩,em.injective⟩
  have into {u v : V} (hu : H.connectedComponentMk u=C) (hv : H.Adj u v) : H.connectedComponentMk v=C := (ConnectedComponent.sound hv.reachable).symm.trans hu
  have low (z : Fin (Fintype.card C)) : 2 ≤ W.degree z := by
    obtain ⟨a,b,ha,hb,hab⟩ := two (e z).val
    let a' : C := ⟨a,into (e z).property ha⟩
    let b' : C := ⟨b,into (e z).property hb⟩
    rw [← W.card_neighborFinset_eq_degree]; apply Finset.one_lt_card.mpr
    refine ⟨e.symm a',(W.mem_neighborFinset ..).mpr ?_,e.symm b',(W.mem_neighborFinset ..).mpr ?_,?_⟩
    · change H.Adj (e z).val (e (e.symm a')).val; rw [e.apply_symm_apply]; exact ha
    · change H.Adj (e z).val (e (e.symm b')).val; rw [e.apply_symm_apply]; exact hb
    · intro he; exact hab (congrArg Subtype.val (e.symm.injective he))
  let v : C := ⟨i,rfl⟩
  have high : 2 < W.degree (e.symm v) := by
    let a' : C := ⟨a,into rfl ha⟩
    let b' : C := ⟨b,into rfl hb⟩
    let c' : C := ⟨c,into rfl hc⟩
    rw [← W.card_neighborFinset_eq_degree]; apply Finset.two_lt_card.mpr
    have mem (x : C) (hx : H.Adj i x.val) : e.symm x ∈ W.neighborFinset (e.symm v) := by
      apply (W.mem_neighborFinset ..).mpr; change H.Adj (e (e.symm v)).val (e (e.symm x)).val; simpa using hx
    exact ⟨_,mem a' ha,_,mem b' hb,_,mem c' hc,fun he => ab (congrArg Subtype.val (e.symm.injective he)),fun he => ac (congrArg Subtype.val (e.symm.injective he)),fun he => bc (congrArg Subtype.val (e.symm.injective he))⟩
  exact (not_lt_of_ge (le_of_eq (thin _ W copy (iso.connected_iff.mpr C.connected_toSimpleGraph) low (e.symm v)))) high
