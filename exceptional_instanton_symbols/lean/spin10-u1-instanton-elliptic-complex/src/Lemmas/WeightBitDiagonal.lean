import Lemmas.WeightDiagonalAux
import Lemmas.WeightGammaCert
namespace Spin10InstantonComplex
noncomputable section

def bitScale (p : Fin 5) (b : Bool) : CV := fun j => (bitFactor p b j : ℂ)

theorem weightDiag_splitJ (p : Fin 5) (b : Bool) : weightDiag (bitScale p b) 2 splitJ = (2 : ℂ) • splitJ := by
  ext t
  simp only [weightDiag, LinearMap.coe_mk, AddHom.coe_mk, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, splitJ, bitScale]
  split_ifs with h
  · simp only [mul_one]
    exact_mod_cast bitJ_cert (t.val 0) (t.val 1) h p b
  · simp

theorem weightDiag_splitCol (m n : Fin 10) (hmn : m < n) (p : Fin 5) (b : Bool) :
  weightDiag (bitScale p b) 2 (splitCol m n) =
    ((bitAlpha m n p : ℂ) / 2) • splitCol m n + ((bitBeta m n p b : ℂ) / 2) • splitCol (bitPartner m n p) (bitPartner n m p) := by
  ext t
  simp only [weightDiag, LinearMap.coe_mk, AddHom.coe_mk, Fin.prod_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, splitCol_word, bitScale]
  let r := t.val 0
  let c := t.val 1
  by_cases hc : 16 ≤ c.val
  · obtain ⟨he, h⟩ := bitGamma_cert m n hmn c hc p
    by_cases hr : r.val < 16 ∧ r = (gammaWord m n c).1
    · have h₁ : (t.val 0).val < 16 ∧ 16 ≤ (t.val 1).val ∧ t.val 0 = (gammaWord m n (t.val 1)).1 := ⟨hr.1,hc,hr.2⟩
      have h₂ : (t.val 0).val < 16 ∧ 16 ≤ (t.val 1).val ∧ t.val 0 = (gammaWord (bitPartner m n p) (bitPartner n m p) (t.val 1)).1 := ⟨hr.1,hc,hr.2.trans he⟩
      simp only [ite_eq_left h₁, ite_eq_left h₂]
      have h' : (2:ℂ) * (bitFactor p b r : ℂ) * (bitFactor p b c : ℂ) * ((gammaWord m n c).2 : ℂ) = (bitAlpha m n p : ℂ) * ((gammaWord m n c).2 : ℂ) + (bitBeta m n p b : ℂ) * ((gammaWord (bitPartner m n p) (bitPartner n m p) c).2 : ℂ) := by
        rw [hr.2]
        exact_mod_cast h b
      dsimp only [r,c] at h'
      linear_combination h' / 2
    · have h₁ : ¬ ((t.val 0).val < 16 ∧ 16 ≤ (t.val 1).val ∧ t.val 0 = (gammaWord m n (t.val 1)).1) := fun w => hr ⟨w.1,w.2.2⟩
      have h₂ : ¬ ((t.val 0).val < 16 ∧ 16 ≤ (t.val 1).val ∧ t.val 0 = (gammaWord (bitPartner m n p) (bitPartner n m p) (t.val 1)).1) := fun w => hr ⟨w.1,w.2.2.trans he.symm⟩
      simp [h₁,h₂]
  · simp [show ¬ 16 ≤ (t.val 1).val from hc]

theorem bitScale_preserves_splitTwo (p : Fin 5) (b : Bool) : ∀ w ∈ splitTwo, weightDiag (bitScale p b) 2 w ∈ splitTwo := by
  change splitTwo ≤ splitTwo.comap (weightDiag (bitScale p b) 2)
  unfold splitTwo at *
  apply Submodule.span_le.mpr
  intro w hw
  change weightDiag (bitScale p b) 2 w ∈ splitTwo
  rcases hw with rfl | ⟨m,n,hmn,rfl⟩
  · rw [weightDiag_splitJ]
    exact splitTwo.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
  · rw [weightDiag_splitCol m n hmn p b]
    have hc (i j : Fin 10) (hij : i < j) : splitCol i j ∈ splitTwo := Submodule.subset_span (Set.mem_insert_of_mem _ ⟨i,j,hij,rfl⟩)
    exact splitTwo.add_mem (splitTwo.smul_mem _ (hc _ _ hmn)) (splitTwo.smul_mem _ (hc _ _ (bitPartner_order m n hmn p)))

theorem splitGrow_bit_diagonal (k : ℕ) (z : CV) (p : Fin 5) (b : Bool) : splitGrow k (fun j => (if splitWeight j p = b then (2:ℂ) else 1) * z j) = splitGrow k z := by
  have hd (j : Fin 32) : bitScale p b j ≠ 0 := by simp [bitScale, bitFactor]; split_ifs <;> norm_num
  have he (j : Fin 32) : bitScale p b j = (if splitWeight j p = b then (2:ℂ) else 1) := by simp [bitScale, bitFactor]
  simpa only [he] using splitGrow_diag_of_two (bitScale p b) hd (bitScale_preserves_splitTwo p b) k z
end
end Spin10InstantonComplex
