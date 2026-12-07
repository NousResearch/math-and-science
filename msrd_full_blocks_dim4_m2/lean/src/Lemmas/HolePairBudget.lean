import Mathlib
noncomputable section
open scoped Classical
def SRhit {I K : Type} (a b : I → K) (i j : I) : ℕ := if i ≠ j ∧ (a i = a j ∨ b i = b j) then 1 else 0
def SRload {I K : Type} [Fintype I] (a b : I → K) : ℕ := ∑ i, ∑ j, SRhit a b i j
def SRgood (F K : Type) [Field F] [Fintype F] [Field K] [Algebra F K] (a b : Fˣ → K) : Prop :=
  let mark := fun (i : Fˣ) (z : K) => z^(Fintype.card F+1) = algebraMap F K (i : F)
  (∀ i j, i ≠ j → ∀ z, mark i z → a i*z+b i ≠ a j*z+b j) ∧ (∀ (i j k : Fˣ), i ≠ j → j ≠ k → i ≠ k → ∀ (m n v : K), (m ≠ 0 ∨ n ≠ 0 ∨ v ≠ 0) → ¬ ((∃ z, mark i z ∧ v*(a i*z+b i)=m*z+n) ∧ (∃ z, mark j z ∧ v*(a j*z+b j)=m*z+n) ∧ (∃ z, mark k z ∧ v*(a k*z+b k)=m*z+n)))
theorem srColumns {P I K : Type} [Fintype P] [Fintype I] (A B : P → I → K) (H : ∀ i j, i ≠ j → (∑ p, SRhit (A p) (B p) i j) ≤ 2) : (∑ p, SRload (A p) (B p)) ≤ 2*Fintype.card I*(Fintype.card I-1) := by
  classical
  unfold SRload
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : I, ∑ j : I, ∑ p : P, SRhit (A p) (B p) i j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ ≤ ∑ _i : I, ((Fintype.card I - 1) * 2) := by
      apply Finset.sum_le_sum
      intro i _
      let f := fun j : I => ∑ p : P, SRhit (A p) (B p) i j
      have hz : f i = 0 := by simp [f, SRhit]
      change ∑ j, f j ≤ _
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hz, add_zero]
      calc
        _ ≤ ∑ _j ∈ (Finset.univ.erase i), (2 : ℕ) := Finset.sum_le_sum fun j hj => H i j (Finset.ne_of_mem_erase hj).symm
        _ = _ := by simp [Finset.card_erase_of_mem]
    _ = _ := by simp; ring
