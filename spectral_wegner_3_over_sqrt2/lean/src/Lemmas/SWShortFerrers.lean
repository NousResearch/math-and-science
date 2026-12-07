import Lemmas.SWBase

theorem swShortFerrers {L k : ℕ} (a : Fin L → ℕ) (d : Fin L → Fin L → ℕ) (ds : ∀ i j, d i j = d j i) (p : Fin L → Fin L) (inv : ∀ i, p (p i) = i) (pair : ∀ i j, i ≠ j → 0 < a i → 0 < a j → k < a i + a j + d i j → p i = j) (body : ∀ i j, a j + d i j ≤ k) : ∃ (c : Fin L → ℕ) (f : Fin L → ℕ → Fin L × ℕ), (∀ i, c i ≤ a i) ∧ (∀ i j, i ≠ j → 0 < c i → 0 < c j → c i + c j + d i j ≤ k) ∧ (∀ i t, 0 < t → t ≤ a i → 0 < (f i t).2 ∧ (f i t).2 ≤ c (f i t).1) ∧ ∀ i j t u, 0<t → t≤a i → 0<u → u≤a j → f i t = f j u → (i=j ∧ t=u) ∨ (i≠j ∧ k<t+u+d i j) := by
  classical
  let c (i : Fin L) := if i < p i then min (a i) (k - d i (p i) - a (p i)) else a i
  have cle (i) : c i ≤ a i := by dsimp [c]; split <;> omega
  let f (i : Fin L) (t : ℕ) : Fin L × ℕ := if t ≤ c i then (i,t) else (p i,k+1-d i (p i)-t)
  have moved (i : Fin L) (t : ℕ) (ht : t ≤ a i) (hm : ¬t ≤ c i) : i ≠ p i ∧ c (p i) = a (p i) ∧ 0 < k+1-d i (p i)-t ∧ k+1-d i (p i)-t ≤ c (p i) := by
    have H : i < p i := by by_contra hn; simp [c,hn] at hm; omega
    have hc : c (p i) = a (p i) := by simp [c,inv,not_lt_of_ge H.le]
    have hb := body (p i) i; rw [ds (p i) i] at hb
    have hb' := body i (p i)
    simp only [c,ite_eq_left H] at hm
    exact ⟨H.ne,hc,by omega,by omega⟩
  refine ⟨c,f,cle,?_,?_,?_⟩
  · intro i j ne hi hj
    by_contra! hbad
    have ci := cle i; have cj := cle j
    have e := pair i j ne (by omega) (by omega) (by omega)
    subst j
    have hb := body i (p i)
    have hd := ds (p i) i
    by_cases H : i < p i
    · have hc : c i = min (a i) (k-d i (p i)-a (p i)) := by simp [c,H]
      omega
    · have hp : p i < i := lt_of_le_of_ne (le_of_not_gt H) ne.symm
      have hc : c (p i) = min (a (p i)) (k-d (p i) i-a i) := by dsimp only [c]; rw [inv,ite_eq_left hp]
      have hb' := body (p i) i
      omega
  · intro i t ht ha
    dsimp only [f]; split
    · exact ⟨ht,by assumption⟩
    · rename_i hn; exact (moved i t ha hn).2.2
  · intro i j t u ht hti hu huj he
    dsimp only [f] at he
    split at he <;> rename_i H
    · split at he <;> rename_i J
      · exact Or.inl (Prod.ext_iff.1 he)
      · obtain ⟨e,z⟩ := Prod.ext_iff.1 he
        change i = p j at e
        change t = k+1-d j (p j)-u at z
        subst i
        have h := moved j u huj J
        have hd := ds j (p j)
        exact Or.inr ⟨h.1.symm, by omega⟩
    · split at he <;> rename_i J
      · obtain ⟨e,z⟩ := Prod.ext_iff.1 he
        change p i = j at e
        change k+1-d i (p i)-t = u at z
        subst j
        have h := moved i t hti H
        exact Or.inr ⟨h.1, by omega⟩
      · obtain ⟨e,z⟩ := Prod.ext_iff.1 he
        change p i = p j at e
        have ij : i = j := by simpa only [inv] using congrArg p e
        subst j
        change k+1-d i (p i)-t = k+1-d i (p i)-u at z
        have hb := body (p i) i; rw [ds (p i) i] at hb
        exact Or.inl ⟨rfl,by omega⟩
