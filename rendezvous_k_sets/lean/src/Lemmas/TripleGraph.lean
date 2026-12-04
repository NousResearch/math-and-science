import Lemmas.AutomataCore

namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]

theorem rdv3_word_closed (A : DFA n α) {C : Finset (Fin n)}
    (hC : ∀ a x, x ∈ C → A.step a x ∈ C) (w : List α) {x : Fin n} (hx : x ∈ C) :
    applyWord A w x ∈ C := by
  induction w generalizing x with
  | nil => exact hx
  | cons a w ih => exact ih (hC a x hx)

/-- The noninitial, nonterminal pairs on a shortest path from any good edge
    are distinct and bad in both orientations. -/
theorem rdv3_good_path_count (A : DFA n α) (hs : IsSynchronizing A)
    (C : Finset (Fin n)) (hC : ∀ a x, x ∈ C → A.step a x ∈ C)
    (S : Fin n → Finset (Fin n)) (r : ℕ)
    (hr : ∀ x ∈ C, r ≤ (C ∩ S x).card)
    (he : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ y ∈ S x) :
    ∃ (x y : Fin n) (w : List α), x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ y ∈ S x ∧
      applyWord A w x = applyWord A w y ∧ 2 * (w.length - 1) ≤ C.card * (C.card - r) := by
  classical
  let P := fun l : ℕ => ∃ (x y : Fin n) (w : List α), x ∈ C ∧ y ∈ C ∧ x ≠ y ∧ y ∈ S x ∧ applyWord A w x = applyWord A w y ∧ w.length = l
  obtain ⟨u,q,hu⟩ := hs
  obtain ⟨x₀,hx₀,y₀,hy₀,hn₀,he₀⟩ := he
  have ex : ∃ l, P l := ⟨_,x₀,y₀,u,hx₀,hy₀,hn₀,he₀,(hu _).trans (hu _).symm,rfl⟩
  obtain ⟨x,y,w,hx,hy,hxy,hsx,hend,hw⟩ := Nat.find_spec ex
  have hmin : ∀ l, P l → w.length ≤ l := fun l hl => hw.trans_le (Nat.find_min' ex hl)
  refine ⟨x,y,w,hx,hy,hxy,hsx,hend,?_⟩
  let I := Fin (w.length - 1)
  let t (i : I) := i.val + 1
  have ht (i : I) : t i < w.length := by dsimp [t]; have := i.isLt; omega
  let X (i : I) := applyWord A (w.take (t i)) x
  let Y (i : I) := applyWord A (w.take (t i)) y
  have hX (i : I) : X i ∈ C := rdv3_word_closed A hC _ hx
  have hY (i : I) : Y i ∈ C := rdv3_word_closed A hC _ hy
  have suffix (i : I) : applyWord A (w.drop (t i)) (X i) = applyWord A (w.drop (t i)) (Y i) := by
    simpa only [X,Y,← applyWord_append, List.take_append_drop] using hend
  have minTail (i : I) (v : List α) (hv : applyWord A v (X i) = applyWord A v (Y i)) : w.length - t i ≤ v.length := by
    have hl := hmin ((w.take (t i) ++ v).length) ⟨x,y,_,hx,hy,hxy,hsx,by simpa only [applyWord_append] using hv,rfl⟩
    simp only [List.length_append, List.length_take, min_eq_left (ht i).le] at hl
    omega
  have neXY (i : I) : X i ≠ Y i := by
    intro e
    have hm := minTail i [] e
    simp only [List.length_nil] at hm
    have := ht i; omega
  have bad (i : I) : Y i ∉ S (X i) ∧ X i ∉ S (Y i) := by
    have hshort : (w.drop (t i)).length < w.length := by simp only [List.length_drop]; have := ht i; dsimp [t] at *; omega
    constructor <;> intro e
    · exact (not_le_of_gt hshort) (hmin _ ⟨_,_,_,hX i,hY i,neXY i,e,suffix i,rfl⟩)
    · exact (not_le_of_gt hshort) (hmin _ ⟨_,_,_,hY i,hX i,(neXY i).symm,e,(suffix i).symm,rfl⟩)
  let f : I × Bool → (z : Fin n) × Fin n := fun p => if p.2 then ⟨X p.1,Y p.1⟩ else ⟨Y p.1,X p.1⟩
  let B := C.sigma (fun z => C \ S z)
  have fmem (p : I × Bool) : f p ∈ B := by
    obtain ⟨i,b⟩ := p; cases b <;> simp [f,B,hX,hY,(bad i).1,(bad i).2]
  have inj : Function.Injective f := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have hpair : (X i = X j ∧ Y i = Y j) ∨ (X i = Y j ∧ Y i = X j) := by
      cases b <;> cases c <;> simp [f, Sigma.ext_iff] at eq <;> tauto
    have sw (v : List α) : applyWord A v (X i) = applyWord A v (Y i) ↔ applyWord A v (X j) = applyWord A v (Y j) := by
      rcases hpair with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b]; exact eq_comm
    have ab := minTail i _ ((sw _).mpr (suffix j))
    have ba := minTail j _ ((sw _).mp (suffix i))
    simp only [List.length_drop] at ab ba
    have hij : i = j := by apply Fin.ext; have := ht i; have := ht j; dsimp [t] at *; omega
    subst j
    cases b <;> cases c <;> simp_all [f, Sigma.ext_iff]
  have cnt := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (I × Bool))) (t := B) f (fun p _ => fmem p) inj.injOn
  have ub : B.card ≤ C.card * (C.card - r) := by
    rw [Finset.card_sigma]; calc
      _ ≤ ∑ _ ∈ C, (C.card - r) := Finset.sum_le_sum (fun z hz => by have h := Finset.card_sdiff_add_card_inter C (S z); have := hr z hz; omega)
      _ = _ := by simp
  simpa [I, Nat.mul_comm] using cnt.trans ub

end RendezvousKSets
