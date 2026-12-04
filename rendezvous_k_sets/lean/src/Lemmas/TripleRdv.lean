import Lemmas.AutomataCore
import Lemmas.TripleGraph

namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]

theorem rdv3_of_double_and_image (A : DFA n α) (u v : List α) (x y : Fin n)
    (hne : x ≠ y) (hd : 2 ≤ (Finset.univ.filter (fun z => applyWord A u z = x)).card)
    (hy : y ∈ Finset.univ.image (applyWord A u)) (hv : applyWord A v x = applyWord A v y) :
    HasRendezvous A 3 (u.length + v.length) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hd
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hy
  have ha' := (Finset.mem_filter.mp ha).2
  have hb' := (Finset.mem_filter.mp hb).2
  have hac : a ≠ c := fun e => hne (ha'.symm.trans (e ▸ hc))
  have hbc : b ≠ c := fun e => hne (hb'.symm.trans (e ▸ hc))
  refine ⟨u ++ v, applyWord A v x, by simp, ?_⟩
  have sub : ({a,b,c} : Finset (Fin n)) ⊆ Finset.univ.filter (fun z => applyWord A (u ++ v) z = applyWord A v x) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> simp [applyWord_append, ha', hb', hc, hv]
  have h := Finset.card_le_card sub
  simpa [hab,hac,hbc] using h

theorem rdv3_double_prefixes (A : DFA n α) (hs : IsSynchronizing A)
    (C : Finset (Fin n)) (hc : 2 ≤ C.card) (hC : ∀ a x, x ∈ C → A.step a x ∈ C)
    (hreach : ∀ x ∈ C, ∀ y ∈ C, ∃ w : List α, w.length < C.card ∧ applyWord A w x = y) :
    ∀ x ∈ C, ∃ w : List α, w.length ≤ C.card ∧ 2 ≤ (Finset.univ.filter (fun z => applyWord A w z = x)).card := by
  classical
  have h : ∃ (a : α) (p q : Fin n), p ∈ C ∧ q ∈ C ∧ p ≠ q ∧ A.step a p = A.step a q := by
    by_contra! h
    have ih : ∀ (w : List α) (p q : Fin n), p ∈ C → q ∈ C → p ≠ q → applyWord A w p ≠ applyWord A w q := by
      intro w; induction w with
      | nil => exact fun _ _ _ _ h => h
      | cons a w ih => exact fun p q hp hq hn => ih _ _ (hC a p hp) (hC a q hq) (h a p q hp hq hn)
    obtain ⟨p,hp,q,hq,hn⟩ := Finset.one_lt_card.mp hc
    obtain ⟨w,z,hw⟩ := hs
    exact ih w p q hp hq hn ((hw p).trans (hw q).symm)
  obtain ⟨a,p,q,hp,_,hn,he⟩ := h
  intro x hx
  obtain ⟨w,hw,hend⟩ := hreach _ (hC a _ hp) x hx
  refine ⟨a :: w,by simp; omega,Finset.one_lt_card.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hend⟩,q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hn⟩⟩
  change applyWord A w (A.step a q) = x
  rwa [← he]

theorem rdv3_high_rank (A : DFA n α) (hs : IsSynchronizing A)
    (C : Finset (Fin n)) (hc : 2 ≤ C.card) (hC : ∀ a x, x ∈ C → A.step a x ∈ C)
    (hreach : ∀ x ∈ C, ∀ y ∈ C, ∃ w : List α, w.length < C.card ∧ applyWord A w x = y)
    (r : ℕ) (hr : 2 ≤ r) (hrank : ∀ w : List α, w.length ≤ C.card → r ≤ (C.image (applyWord A w)).card) :
    ∃ L : ℕ, HasRendezvous A 3 L ∧ L ≤ C.card + 1 + C.card * (C.card - r) / 2 := by
  classical
  let u (x : Fin n) : List α := if hx : x ∈ C then Classical.choose (rdv3_double_prefixes A hs C hc hC hreach x hx) else []
  have u_spec (x : Fin n) (hx : x ∈ C) : (u x).length ≤ C.card ∧ 2 ≤ (Finset.univ.filter (fun z => applyWord A (u x) z = x)).card := by
    simpa [u,hx] using (Classical.choose_spec (rdv3_double_prefixes A hs C hc hC hreach x hx))
  let S (x : Fin n) := C.image (applyWord A (u x))
  have sub (x : Fin n) : S x ⊆ C := Finset.image_subset_iff.mpr (fun z hz => rdv3_word_closed A hC _ hz)
  have rk (x : Fin n) (hx : x ∈ C) : r ≤ (C ∩ S x).card := by
    rw [Finset.inter_eq_right.mpr (sub x)]; exact hrank _ (u_spec x hx).1
  have he : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ y ∈ S x := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    obtain ⟨y,hy,hyx⟩ := Finset.exists_mem_ne (s := S x) (lt_of_lt_of_le (by omega : 1 < r) (hrank _ (u_spec x hx).1)) x
    exact ⟨x,hx,y,sub x hy,hyx.symm,hy⟩
  obtain ⟨x,y,v,hx,_,hne,hy,hv,hbound⟩ := rdv3_good_path_count A hs C hC S r rk he
  have hy' : y ∈ Finset.univ.image (applyWord A (u x)) := Finset.image_mono _ (Finset.subset_univ C) hy
  refine ⟨_,rdv3_of_double_and_image A _ v x y hne (u_spec x hx).2 hy' hv,?_⟩
  have := (u_spec x hx).1
  omega

end RendezvousKSets
