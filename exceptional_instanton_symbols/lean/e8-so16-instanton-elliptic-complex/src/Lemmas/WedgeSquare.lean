import Lemmas.Model

namespace E8So16InstantonComplex
private def face {k : ℕ} (t : IncTuple (k+1)) (i : Fin (k+1)) : IncTuple k :=
  ⟨t.1 ∘ i.succAbove, t.2.comp (Fin.strictMono_succAbove i)⟩

private theorem wedge_apply {k : ℕ} (x : V) (u : Form k) (t : IncTuple (k+1)) :
    (wedge1 x u) t = ∑ i, (-1 : ℝ) ^ i.val * x (t.val i) * u (face t i) := rfl

private theorem faces {k : ℕ} (t : IncTuple (k+2)) (i : Fin (k+2)) (j : Fin (k+2-1)) :
    face (face t (i.succAbove j)) (j.predAbove i) = face (face t i) j := by
  apply Subtype.ext
  funext a
  exact congrArg t.1 (Fin.succAbove_succAbove_succAbove_predAbove i j a)

private theorem sign_swap {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    (-1 : ℝ) ^ (i.succAbove j).val * (-1 : ℝ) ^ (j.predAbove i).val =
      - ((-1 : ℝ) ^ i.val * (-1 : ℝ) ^ j.val) := by
  by_cases h : j.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
    have hp : (i.pred (Fin.ne_zero_of_lt h)).val + 1 = i.val := by simp; omega
    rw [← hp, pow_succ]
    simp [mul_comm]
  · have hh := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ hh, Fin.predAbove_of_le_castSucc _ _ hh]
    simp [pow_succ, mul_comm]

private def wedgeTerm {k : ℕ} (x : V) (u : Form k) (t : IncTuple (k+2))
    (p : Fin (k+2) × Fin (k+1)) : ℝ :=
  ((-1 : ℝ) ^ p.1.val * (-1 : ℝ) ^ p.2.val) *
    (x (t.val p.1) * x (t.val (p.1.succAbove p.2))) * u (face (face t p.1) p.2)

theorem wedge_square (k : ℕ) (x : V) (u : Form k) : wedge1 x (wedge1 x u) = 0 := by
  classical
  ext t
  change (wedge1 x (wedge1 x u)) t = 0
  calc
    _ = ∑ p, wedgeTerm x u t p := by
      rw [Fintype.sum_prod_type]
      simp only [wedge_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      simp only [wedgeTerm, face, Function.comp_apply]
      ring
    _ = 0 := by
      refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
      · rintro ⟨i,j⟩ _
        simp only [wedgeTerm, sign_swap, faces, Fin.succAbove_succAbove_predAbove]
        ring
      · rintro ⟨i,j⟩ _ _ h
        exact Fin.succAbove_ne i j (congrArg Prod.fst h)
      · rintro ⟨i,j⟩ _
        simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

end E8So16InstantonComplex
