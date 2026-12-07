import Lemmas.SWShortGeometry
import Lemmas.SWShortFerrers

theorem swShortShallow {L k : ℕ} {h : Fin L → ℕ} (hp : swPacked L h) (hl : L/2 ≤ k) :
    let a := fun i => min (h i) (k-L/2)
    let d := fun (i j : Fin L) => swCirc L i.val j.val
    ∃ (c : Fin L → ℕ) (f : Fin L → ℕ → Fin L × ℕ),
      (∀ i, c i ≤ a i) ∧
      (∀ i j, i ≠ j → 0 < c i → 0 < c j → c i + c j + d i j ≤ k) ∧
      (∀ i t, 0 < t → t ≤ a i → 0 < (f i t).2 ∧ (f i t).2 ≤ c (f i t).1) ∧
      ∀ i j t u, 0<t → t≤a i → 0<u → u≤a j → f i t = f j u → (i=j ∧ t=u) ∨ (i≠j ∧ k<t+u+d i j) := by
  classical
  intro a d
  let R (i j : Fin L) := i ≠ j ∧ 0 < a i ∧ 0 < a j ∧ k < a i + a j + d i j
  have ds (i j) : d i j = d j i := by dsimp [d,swCirc]; omega
  have sym {i j} (H : R i j) : R j i := by
    obtain ⟨ne,hi,hj,he⟩ := H
    exact ⟨ne.symm,hj,hi,by rw [ds j i]; omega⟩
  have au (i) : a i ≤ k-L/2 := Nat.min_le_right ..
  have ah (i) : a i ≤ h i := Nat.min_le_left ..
  have unique {i j m} (H : R i j) (Q : R i m) : j = m := by
    by_contra hne
    obtain ⟨_,hi,hj,he⟩ := H
    obtain ⟨_,_,hm,hh⟩ := Q
    have := au i
    have gap := swShortAntipodes i j m (a j) (a m) (by change L/2 < d i j + a j; omega) (by change L/2 < d i m + a m; omega)
    have ha := ah j; have hb := ah m
    have sep := hp.2 j m hne (by omega) (by omega)
    omega
  let p (i : Fin L) := if H : ∃ j, R i j then H.choose else i
  have eq {i j} (H : R i j) : p i = j := by
    have ex : ∃ j, R i j := ⟨j,H⟩
    simpa [p,ex] using (unique ex.choose_spec H)
  have inv (i) : p (p i) = i := by
    by_cases H : ∃ j, R i j
    · obtain ⟨j,hj⟩ := H; rw [eq hj,eq (sym hj)]
    · have he : p i = i := by simp [p,H]
      rw [he,he]
  apply swShortFerrers a d ds p inv
  · intro i j ne hi hj hh; exact eq ⟨ne,hi,hj,hh⟩
  · intro i j
    have hi := i.isLt; have hj := j.isLt
    have := au j
    dsimp [d,swCirc]; omega
