import Mathlib
def sbDegree (m : ℕ) := Nat.sqrt ((m-1)/16) + 1
def sbNodes (m : ℕ) : Finset ℕ := insert 0 ((Finset.range (sbDegree m)).image (fun j => 1+16*j^2))
noncomputable def sbRaw (m t : ℕ) : ℝ := if t ∈ sbNodes m then (-1:ℝ)^(sbDegree m) / ∏ u ∈ (sbNodes m).erase t, ((t:ℝ)-(u:ℝ)) else 0
theorem sb_witness_nodes {m : ℕ} (hm : 1 ≤ m) : (sbNodes m).card = sbDegree m + 1 ∧ (∀ t ∈ sbNodes m, t ≤ m) ∧ Real.sqrt (m:ℝ) ≤ 4*(sbDegree m:ℝ) := by
  have hinj : Function.Injective (fun j : ℕ => 1+16*j^2) := by
    intro a b h
    apply (pow_left_inj₀ (Nat.zero_le a) (Nat.zero_le b) (by decide : 2 ≠ 0)).mp
    change 1 + 16 * a ^ 2 = 1 + 16 * b ^ 2 at h
    omega
  have hz : 0 ∉ (Finset.range (sbDegree m)).image (fun j : ℕ => 1+16*j^2) := by
    simp [Finset.mem_image]
  refine ⟨?_, ?_, ?_⟩
  · rw [sbNodes, Finset.card_insert_of_notMem hz, Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro t ht
    simp only [sbNodes, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at ht
    rcases ht with rfl | ⟨j, hj, rfl⟩
    · omega
    · have hjs : j ≤ Nat.sqrt ((m-1)/16) := by simpa [sbDegree] using hj
      have := Nat.le_sqrt'.mp hjs
      omega
  · have h : (m-1)/16 < (sbDegree m)^2 := Nat.sqrt_lt'.mp (by simp [sbDegree])
    have hh : m ≤ 16*(sbDegree m)^2 := by omega
    have hr : (m:ℝ) ≤ 16*(sbDegree m:ℝ)^2 := by exact_mod_cast hh
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
