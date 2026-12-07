import Lemmas.SWShortGeometry
open SWShortGeom

theorem swShortDeep {L k : ℕ} {h : Fin L → ℕ} (hp : swPacked L h) (hl : L/2 ≤ k) :
    ∃ g : Fin L → ℕ → Fin L,
      (∀ i t, k-L/2 < t → t ≤ h i → g i t ≠ i ∧ swCirc L i.val (g i t).val + t = k+1) ∧
      ∀ i j t u, k-L/2 < t → t ≤ h i → k-L/2 < u → u ≤ h j → g i t = g j u → i = j ∧ t = u := by
  let b (t : ℕ) := min (k+1-t) (L/2)
  let g (i : Fin L) (t : ℕ) : Fin L := ⟨jump i (b t),jump_lt i (Nat.min_le_right ..)⟩
  have disp (i : Fin L) (t : ℕ) (ht : k-L/2 < t) (ha : t ≤ h i) : swCirc L i.val (g i t).val + t = k+1 := by
    have hh := hp.1 i
    have e := jump_dist i (show b t ≤ L/2 from Nat.min_le_right ..)
    change swCirc L i.val (jump i (b t)) + t = k+1
    rw [e]; dsimp [b]; omega
  refine ⟨g,?_,?_⟩
  · intro i t ht ha
    have he := disp i t ht ha
    refine ⟨?_,he⟩
    intro eq
    rw [eq] at he
    have := hp.1 i
    simp [swCirc] at he; omega
  · intro i j t u ht hti hu huj he
    have e : jump i (b t) = jump j (b u) := congrArg Fin.val he
    have gap := jump_eq_gap (show b t ≤ L/2 from Nat.min_le_right ..) (show b u ≤ L/2 from Nat.min_le_right ..) e
    have ij : i = j := by
      by_contra ne
      have sep := hp.2 i j ne (by omega) (by omega)
      have hi := hp.1 i; have hj := hp.1 j
      dsimp [b] at gap; omega
    subst j
    have e1 := disp i t ht hti; have e2 := disp i u hu huj
    rw [he] at e1
    exact ⟨rfl,by omega⟩
