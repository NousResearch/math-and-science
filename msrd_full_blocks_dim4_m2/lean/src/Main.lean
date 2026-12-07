import Lemmas.Saturation
namespace MSRDFullBlocksDim4
theorem msrd_full_blocks_dim4_m2 :
    ∀ (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K],
      Module.finrank F K = 2 → ∀ (t : ℕ), 4 ≤ t → ∀ (U : Fin t → Submodule F (Fin 4 → K)), (∀ i, Module.finrank F (U i) = 2) → (∀ v : Fin 4 → K, v ≠ 0 → (∑ i : Fin t, Module.finrank F (hyperplaneInter (U i) v)) ≤ 3) → t ≤ Fintype.card F - 1 := by
  intro F K _ _ _ _ _ hd t ht U hr hw
  exact srSaturation F K hd ht U ⟨hr,hw⟩
end MSRDFullBlocksDim4
