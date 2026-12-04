import Lemmas.SinkRestriction
namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]

theorem small_sink_bound (A : DFA n α) (C : Finset (Fin n)) (hc : C.Nonempty) (hC : ∀ a x, x ∈ C → A.step a x ∈ C) (hentry : ∀ x, ∃ w : List α, w.length ≤ n-C.card ∧ applyWord A w x ∈ C) (hpin : ∀ T ⊆ C, 2 ≤ T.card → ∃ v : List α, v.length ≤ (C.card-T.card+2).choose 2 ∧ (T.image (applyWord A v)).card < T.card) (k : ℕ) (hk : C.card ≤ k) (hkn : k ≤ n) : HasRendezvous A k ((k-C.card)*(n-C.card)+(C.card+1).choose 3) := by
  classical
  have gather (j : ℕ) (hj : C.card+j ≤ n) : ∃ (w : List α) (S : Finset (Fin n)), w.length ≤ j*(n-C.card) ∧ S.card = C.card+j ∧ ∀ x ∈ S, applyWord A w x ∈ C := by
    induction j with
    | zero => exact ⟨[],C,by simp,by simp,fun _ h => h⟩
    | succ j ih =>
      obtain ⟨w,S,hw,hS,hIn⟩ := ih (by omega)
      have hn : S.card < (Finset.univ : Finset (Fin n)).card := by simp; omega
      obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hn
      obtain ⟨v,hv,he⟩ := hentry (applyWord A w x)
      refine ⟨w++v,insert x S,?_,?_,?_⟩
      · rw [List.length_append,Nat.succ_mul]; omega
      · rw [Finset.card_insert_of_notMem hx,hS]; omega
      · intro y hy; rw [applyWord_append]; rcases Finset.mem_insert.mp hy with rfl | hy
        · exact he
        · exact word_mem_closed A C hC v (hIn _ hy)
  have reset (j : ℕ) (S : Finset (Fin n)) (hS : S ⊆ C) (hS' : S.Nonempty) (hj : S.card = j) : ∃ (w : List α) (q : Fin n), w.length+(C.card-j+2).choose 3 ≤ (C.card+1).choose 3 ∧ ∀ x ∈ S, applyWord A w x = q := by
    induction j using Nat.strong_induction_on generalizing S with
    | h j ih =>
      have hsc : j ≤ C.card := hj ▸ Finset.card_le_card hS
      have hp := Finset.card_pos.mpr hS'
      by_cases h : j ≤ 1
      · obtain ⟨q,hq⟩ := Finset.card_eq_one.mp (by omega : S.card=1)
        have e : C.card-j+2=C.card+1 := by omega
        exact ⟨[],q,by simp [e],by intro x hx; simpa [hq,applyWord] using hx⟩
      · obtain ⟨v,hv,hd⟩ := hpin S hS (by omega)
        let T := S.image (applyWord A v)
        have sub : T ⊆ C := by intro x hx; obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx; exact word_mem_closed A C hC v (hS hy)
        have lt : T.card < j := lt_of_lt_of_eq hd hj
        obtain ⟨w,q,hw,he⟩ := ih T.card lt T sub (hS'.image _) rfl
        have lep : C.card-j+2+1 ≤ C.card-T.card+2 := by omega
        have H := Nat.choose_le_choose 3 lep
        rw [Nat.choose_succ_succ (C.card-j+2) 2] at H
        change (C.card-j+2).choose 2 + (C.card-j+2).choose 3 ≤ (C.card-T.card+2).choose 3 at H
        rw [hj] at hv
        exact ⟨v++w,q,by rw [List.length_append]; omega,fun x hx => by rw [applyWord_append]; exact he _ (Finset.mem_image_of_mem _ hx)⟩
  obtain ⟨u,T,hu,hT,hIn⟩ := gather (k-C.card) (by omega)
  obtain ⟨v,q,hv,hv'⟩ := reset C.card C (by rfl) hc rfl
  refine ⟨u++v,q,by rw [List.length_append]; omega,?_⟩
  have sub : T ⊆ Finset.univ.filter (fun x => applyWord A (u++v) x = q) := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [applyWord_append]; exact hv' _ (hIn x hx)⟩
  have hp := Finset.card_le_card sub
  omega
end RendezvousKSets
