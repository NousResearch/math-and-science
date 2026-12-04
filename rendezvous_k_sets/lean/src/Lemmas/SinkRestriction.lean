import Lemmas.SinkSCC
namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]

theorem restrict_component (A : DFA n α) (hs : IsSynchronizing A) (C : Finset (Fin n)) (hne : C.Nonempty) (hC : ∀ a x, x ∈ C → A.step a x ∈ C) (hr : ∀ x ∈ C, ∀ y ∈ C, ∃ w : List α, w.length < C.card ∧ applyWord A w x = y) : ∃ B : DFA C.card α, IsSynchronizing B ∧ (∀ i j : Fin C.card, ∃ w : List α, w.length ≤ C.card ∧ applyWord B w i = j) ∧ (∀ k L : ℕ, HasRendezvous B k L → HasRendezvous A k L) ∧ (∀ T ⊆ C, 2 ≤ T.card → ∃ w : List α, w.length ≤ (C.card-T.card+2).choose 2 ∧ (T.image (applyWord A w)).card < T.card) := by
  classical
  let e := C.equivFin
  let f (i : Fin C.card) : Fin n := (e.symm i).val
  have fi : Function.Injective f := Subtype.val_injective.comp e.symm.injective
  have mem (i : Fin C.card) : f i ∈ C := (e.symm i).property
  have sur {x : Fin n} (hx : x ∈ C) : ∃ i, f i = x := ⟨e ⟨x,hx⟩, by simp [f]⟩
  let B : DFA C.card α := ⟨fun a i => e ⟨A.step a (f i),hC _ _ (mem i)⟩⟩
  have ev (w : List α) (i : Fin C.card) : f (applyWord B w i) = applyWord A w (f i) := by
    induction w generalizing i with
    | nil => rfl
    | cons a w ih => simp only [applyWord,ih]; congr 1; simp [f,B]
  refine ⟨B,?_,?_,?_,?_⟩
  · obtain ⟨w,p,hw⟩ := hs
    obtain ⟨x,hx⟩ := hne
    obtain ⟨i,hi⟩ := sur (hw x ▸ word_mem_closed A C hC w hx : p ∈ C)
    exact ⟨w,i,fun j => fi ((ev w j).trans ((hw _).trans hi.symm))⟩
  · intro i j
    obtain ⟨w,hw,he⟩ := hr _ (mem i) _ (mem j)
    exact ⟨w,hw.le,fi ((ev w i).trans he)⟩
  · rintro k L ⟨w,q,hl,hk⟩
    refine ⟨w,f q,hl,hk.trans (Finset.card_le_card_of_injOn f ?_ (fi.injOn))⟩
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(ev w i).symm.trans (congrArg f (Finset.mem_filter.mp hi).2)⟩
  · intro T hT ht
    let U := Finset.univ.filter (fun i => f i ∈ T)
    have he : U.image f = T := by
      ext x; constructor
      · rintro hx; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx; exact (Finset.mem_filter.mp hi).2
      · intro hx; obtain ⟨i,rfl⟩ := sur (hT hx); exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
    have card : U.card = T.card := by rw [← he, Finset.card_image_of_injective _ fi]
    obtain ⟨w,p,hw⟩ := hs
    obtain ⟨x,hx⟩ := hne
    obtain ⟨i,hi⟩ := sur (hw x ▸ word_mem_closed A C hC w hx : p ∈ C)
    have sync : IsSynchronizing B := ⟨w,i,fun j => fi ((ev w j).trans ((hw _).trans hi.symm))⟩
    obtain ⟨v,hv,hd⟩ := frankl_pin B sync U (card ▸ ht)
    have eq : (U.image (applyWord B v)).image f = T.image (applyWord A v) := by
      rw [←he,Finset.image_image,Finset.image_image]; congr 1; funext j; exact ev v j
    rw [←Finset.card_image_of_injective (U.image (applyWord B v)) fi, eq,card] at hd
    exact ⟨v,card ▸ hv,hd⟩
end RendezvousKSets
