import Lemmas.FrozenForms
namespace Spin10InstantonComplex
private def eraseCoord {k : ℕ} (t : IncTuple (k+1)) (i : Fin (k+1)) : IncTuple k :=
  ⟨t.1 ∘ i.succAbove, t.2.comp (Fin.strictMono_succAbove i)⟩
private theorem eraseSwap {k : ℕ} (t : IncTuple (k+2)) (i : Fin (k+2)) (j : Fin (k+1)) :
    eraseCoord (eraseCoord t (i.succAbove j)) (j.predAbove i) = eraseCoord (eraseCoord t i) j := by
  apply Subtype.ext
  funext a
  exact congrArg t.1 (Fin.succAbove_succAbove_succAbove_predAbove i j a)
private theorem signSwap {n : ℕ} (i : Fin (n+1)) (j : Fin n) :
    (-1 : ℝ)^((i.succAbove j).val+(j.predAbove i).val) = -(-1 : ℝ)^(i.val+j.val) := by
  by_cases hj : j.castSucc < i
  · have hs : i.val+j.val = (i.succAbove j).val+(j.predAbove i).val+1 := by
      simp [Fin.succAbove, Fin.predAbove, hj]
      have h' : j.val < i.val := hj
      omega
    rw [hs, pow_succ]; ring
  · have hs : (i.succAbove j).val+(j.predAbove i).val = (i.val+j.val)+1 := by
      simp [Fin.succAbove, Fin.predAbove, hj]
      omega
    rw [hs, pow_succ]; ring

theorem wedge_square {k : ℕ} (x : V) (w : Form k) : wedge1 x (wedge1 x w) = 0 := by
  classical
  ext t
  let f : Fin (k+2) × Fin (k+1) → ℝ := fun ⟨i,j⟩ =>
    (-1:ℝ)^(i.val+j.val) * x (t.val i) * x (t.val (i.succAbove j)) * w (eraseCoord (eraseCoord t i) j)
  have hz : ∑ p, f p = 0 := by
    apply Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1))
    · rintro ⟨i,j⟩ _
      dsimp only [f]
      rw [eraseSwap, Fin.succAbove_succAbove_predAbove, signSwap]
      ring
    · rintro ⟨i,j⟩ _ _ he
      exact Fin.succAbove_ne i j (congrArg Prod.fst he)
    all_goals simp [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]
  rw [Fintype.sum_prod_type] at hz
  change (∑ i : Fin (k+2), (-1:ℝ)^i.val * x (t.val i) * (∑ j : Fin (k+1), (-1:ℝ)^j.val * x (t.val (i.succAbove j)) * w (eraseCoord (eraseCoord t i) j))) = 0
  simpa only [f, pow_add, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm] using hz
end Spin10InstantonComplex
