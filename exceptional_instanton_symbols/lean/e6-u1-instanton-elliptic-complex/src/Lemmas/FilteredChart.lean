import Mathlib
namespace E6InstantonComplex
/-- A flag with n steps bounds the nilpotence index by n, without a basis. -/
theorem pow_zero_of_lowering_flag {K U : Type*} [Field K] [AddCommGroup U] [Module K U] (N : Module.End K U) (n : ℕ) (F : ℕ → Submodule K U) (lo : F 0 = ⊥) (hi : F n = ⊤) (step : ∀ j < n, ∀ u ∈ F (j+1), N u ∈ F j) : N ^ n = 0 := by
  have iter (m : ℕ) : ∀ j, j+m ≤ n → ∀ u ∈ F (j+m), (N^m) u ∈ F j := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro j hj u hu
      rw [pow_succ,Module.End.mul_apply]
      exact ih j (by omega) _ (step (j+m) (by omega) u (by simpa [Nat.add_assoc] using hu))
  ext1 u
  have hu := iter n 0 (by omega) u (by simp [hi])
  simpa [lo] using hu
/-- The restricted columns already span when the full rank is bounded and the chart is invertible. -/
theorem range_eq_of_filtered_chart {U W Y : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y] (D : W →ₗ[ℂ] Y) (i : U →ₗ[ℂ] W) (h : Y →ₗ[ℂ] U) (t : ℂ) (N : Module.End ℂ U) (ht : t ≠ 0) (hn : IsNilpotent N) (hs : h.comp (D.comp i) = t • LinearMap.id + N) (hr : Module.finrank ℂ D.range ≤ Module.finrank ℂ U) : (D.comp i).range = D.range := by
  let T := algebraMap ℂ (Module.End ℂ U) t
  have hu : IsUnit T := (isUnit_iff_ne_zero.mpr ht).map _
  have he : IsUnit (h.comp (D.comp i)) := by
    rw [hs]; change IsUnit (t • (1 : Module.End ℂ U) + N)
    rw [← Algebra.algebraMap_eq_smul_one]; exact hn.isUnit_add_left_of_commute hu (Algebra.commutes t N).symm
  have hinj := LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot _).mp he)
  have hinj' : Function.Injective (D.comp i) := fun _ _ e => hinj (congrArg h e)
  apply Submodule.eq_of_le_of_finrank_le (LinearMap.range_comp_le_range _ _)
  rwa [LinearMap.finrank_range_of_inj hinj']
end E6InstantonComplex
