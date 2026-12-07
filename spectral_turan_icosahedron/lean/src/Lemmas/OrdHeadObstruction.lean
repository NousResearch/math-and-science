import Lemmas.IndependentHeadPad
open scoped Classical
open SpectralTuranIcosahedron
set_option maxHeartbeats 1500000
theorem icoOrdHeadObstruction {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) (D : ℝ) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hbig : ∀ i, 12*(⌊D⌋₊+1) < (icoPart c i \ R).card) (l h r u v b t : Fin n)
    (ha : ∀ z ∈ ({l,h,r,u,v} : Finset _), z ∈ icoPart c 0 \ R) (hb : ∀ z ∈ ({b,t} : Finset _), z ∈ icoPart c 1 \ R)
    (hn : [l,h,r,u,v].Nodup) (hlh : G.Adj l h) (hrh : G.Adj r h) (huv : G.Adj u v) (hbt : G.Adj b t)
    (hbl : ∀ z ∈ ({l,h,r,u,v} : Finset _), G.Adj b z) (htl : ∀ z ∈ ({l,r,u} : Finset _), G.Adj t z) : False := by
  let f : Fin 12 → Fin n := ![l,b,l,l,l,h,r,t,u,v,l,l]
  let A : Finset (Fin 12) := {0,5,6,8,9}
  let B : Finset (Fin 12) := {1,7}
  have splitS : ∀ i ∈ icoHeadSeed, i ∈ A ∨ i ∈ B := by decide
  have pa : ∀ i ∈ A, icoHeadPart i = 0 := by decide
  have pb : ∀ i ∈ B, icoHeadPart i = 1 := by decide
  have fa : ∀ i ∈ A, f i ∈ ({l,h,r,u,v} : Finset _) := by intro i hi; simp [A] at hi; rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp [f]
  have fb : ∀ i ∈ B, f i ∈ ({b,t} : Finset _) := by intro i hi; simp [B] at hi; rcases hi with rfl|rfl <;> simp [f]
  have hpart (i) (hi : i ∈ icoHeadSeed) : f i ∈ icoPart c (icoHeadPart i) \ R := by
    rcases splitS i hi with a|a
    · rw [pa i a]; exact ha _ (fa i a)
    · rw [pb i a]; exact hb _ (fb i a)
  have dis (i j) (hi : i ∈ A) (hj : j ∈ B) : f i ≠ f j := by
    have H := ha _ (fa i hi); have J := hb _ (fb j hj)
    simp [icoPart] at H J
    intro eq; have e := congrArg c eq; rw [H.1,J.1] at e; contradiction
  simp only [List.nodup_cons,List.mem_cons,not_or,List.nodup_nil,List.not_mem_nil,not_false_eq_true,and_true] at hn
  have injA : Set.InjOn f A := by
    intro i hi j hj eq
    change i ∈ A at hi; change j ∈ A at hj
    simp [A] at hi hj; rcases hi with rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl <;> simp [f] at eq ⊢ <;> grind
  have injB : Set.InjOn f B := by
    intro i hi j hj eq
    change i ∈ B at hi; change j ∈ B at hj
    simp [B] at hi hj; rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [f] at eq ⊢ <;> grind [hbt.ne]
  have inj : Set.InjOn f icoHeadSeed := by
    intro i hi j hj hh
    rcases splitS i hi with ai|bi <;> rcases splitS j hj with aj|bj
    · exact injA ai aj hh
    · exact (dis _ _ ai bj hh).elim
    · exact (dis _ _ aj bi hh.symm).elim
    · exact injB bi bj hh
  have cross (i j) (hi : i ∈ A) (hj : j ∈ B) (hij : i ∉ icoHeadTips ∨ j ∉ icoHeadTips) : G.Adj (f j) (f i) := by
    have HH : j = 1 ∨ j = 7 := by simpa [B] using hj
    rcases HH with rfl|rfl
    · exact hbl _ (fa i hi)
    · have hnot : i ∉ icoHeadTips := hij.resolve_right (by decide)
      have H : i = 0 ∨ i = 6 ∨ i = 8 := (by decide : ∀ k ∈ A, k ∉ icoHeadTips → k = 0 ∨ k = 6 ∨ k = 8) i hi hnot
      rcases H with rfl|rfl|rfl <;> apply htl <;> simp [f]
  obtain ⟨F,_,hF⟩ := icoIndependentHeadPad G c R D hed hbig f inj hpart hlh hrh.symm huv hbt (by
    intro i hi j hj hs ht
    rcases splitS i hi with ai|bi <;> rcases splitS j hj with aj|bj
    · exact (hs ((pa _ ai).trans (pa _ aj).symm)).elim
    · exact (cross _ _ ai bj ht).symm
    · exact cross _ _ aj bi ht.symm
    · exact (hs ((pb _ bi).trans (pb _ bj).symm)).elim)
  exact hf ⟨F,F.injective,hF⟩
