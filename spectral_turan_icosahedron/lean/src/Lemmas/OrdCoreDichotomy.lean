import Lemmas.OrdWeightedLeaf
open scoped Classical
noncomputable section
theorem icoOrdCoreDichotomy {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (C L : Finset (Fin n)) (hL : L ⊆ C) (hX : (C \ L).card ≤ d) (hd : ∀ v ∈ C, (C.filter (G.Adj v)).card ≤ d) (hp : ∀ X ⊆ C, (∑ z ∈ X, (X.filter (G.Adj z)).card) ≤ 4*X.card) (hseed : ∀ l ∈ L, ∀ h ∈ C, ∀ r ∈ L, ∀ u ∈ L, ∀ v ∈ C, [l,h,r,u,v].Nodup → G.Adj l h → G.Adj r h → G.Adj u v → False) : ∃ T ⊆ C, (∀ v ∈ T, (T.filter (G.Adj v)).card ≤ 1) ∧ (∑ v ∈ C, (C.filter (G.Adj v)).card) ≤ (∑ v ∈ T, (T.filter (G.Adj v)).card) + 10*d := by
  by_cases hm : ∀ v ∈ C, (L.filter (G.Adj v)).card ≤ 1
  · refine ⟨L,hL,fun v hv => hm v (hL hv),?_⟩
    have he := icoOrdDSSplit G C L hL
    have hb := icoOrdDSCap (d:=1) G (C\L) L (fun v hv => hm v (Finset.mem_sdiff.mp hv).1)
    have hi : icoOrdDS G (C\L) (C\L) ≤ 4*(C\L).card := hp _ Finset.sdiff_subset
    change icoOrdDS G C C ≤ icoOrdDS G L L + 10*d
    omega
  · push Not at hm
    obtain ⟨h,hC,hbig⟩ := hm
    obtain ⟨l,hl,r,hr,hlr⟩ := Finset.one_lt_card.mp hbig
    obtain ⟨hl,hel⟩ := Finset.mem_filter.mp hl
    obtain ⟨hr,her⟩ := Finset.mem_filter.mp hr
    let Z := C \ {l,h,r}
    let T := Z \ L
    have zC : Z ⊆ C := Finset.sdiff_subset
    have tz : T ⊆ Z := Finset.sdiff_subset
    have tc : T ⊆ C := tz.trans zC
    have siz : (C\Z).card ≤ 3 := by
      have sub : C\Z ⊆ {l,h,r} := by intro v; simp [Z]
      exact (Finset.card_le_card sub).trans (by have a := Finset.card_insert_le l ({h,r} : Finset (Fin n)); have b := Finset.card_insert_le h ({r} : Finset (Fin n)); simp only [Finset.card_singleton] at b; omega)
    have sit : T.card ≤ d := (Finset.card_le_card (show T ⊆ C\L from fun v hv => Finset.mem_sdiff.mpr ⟨tc hv,(Finset.mem_sdiff.mp hv).2⟩)).trans hX
    have del := icoOrdDSDelete G C Z zC
    have cost := icoOrdDSCap G (C\Z) C (fun v hv => hd v (Finset.mem_sdiff.mp hv).1)
    have ez := icoOrdDSDelete G Z T tz
    have zero : icoOrdDS G (Z\T) Z ≤ 0 := by
      apply le_trans (icoOrdDSCap (d:=0) G (Z\T) Z ?_) (by simp)
      intro u hu
      have uz := (Finset.mem_sdiff.mp hu).1
      have ul : u ∈ L := by by_contra hn; exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mpr ⟨uz,hn⟩)
      have hn : Z.filter (G.Adj u) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro v hv huv
        apply hseed l hl h hC r hr u ul v (zC hv) _ hel.symm her.symm huv
        have un := (Finset.mem_sdiff.mp uz).2
        have vn := (Finset.mem_sdiff.mp hv).2
        simp at un vn
        simp [List.nodup_cons]; grind [hel.ne,her.ne,huv.ne]
      simp [hn]
    have st : icoOrdDS G T T ≤ 4*T.card := hp T tc
    refine ⟨∅,Finset.empty_subset _,by simp,?_⟩
    change icoOrdDS G C C ≤ _
    simp
    have small : (C\Z).card*d ≤ 3*d := Nat.mul_le_mul_right _ siz
    omega
