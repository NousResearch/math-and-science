import Mathlib

theorem E6InstantonComplex.nilChartKernel {U Y : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup Y] [Module ℂ Y] (B : U →ₗ[ℂ] Y) (h : Y →ₗ[ℂ] U) (t : ℂ) (ht : t ≠ 0) (N : Module.End ℂ U) (hn : N^7 = 0) (hc : h.comp B = t • LinearMap.id + N) : let F : Module.End ℂ U := ∑ j ∈ Finset.range 7, ((-1 : ℂ)^j * t^(6-j)) • N^j; (t^7 • (LinearMap.id : Module.End ℂ Y) - (B.comp F).comp h).ker = B.range := by
  intro F
  let T := algebraMap ℂ (Module.End ℂ U) t
  have hcomm : Commute (-N) T := (Algebra.commutes t (-N)).symm
  have hF : (∑ j ∈ Finset.range 7, (-N)^j * T^(7-1-j)) = F := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [T]
    rw [Algebra.algebraMap_eq_smul_one, ← neg_one_smul ℂ N, smul_pow, smul_pow]
    simp [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm]
  have he := hcomm.geom_sum₂_mul 7
  rw [hF] at he
  have hT : T = t • (1 : Module.End ℂ U) := Algebra.algebraMap_eq_smul_one t
  have hp : F * (h.comp B) = t^7 • (1 : Module.End ℂ U) := by
    rw [hc]
    change F * (t • (1 : Module.End ℂ U) + N) = _
    rw [hT, show -N - t • (1 : Module.End ℂ U) = -(t • 1 + N) by abel, mul_neg,
      show (-N)^7 = -(N^7) by noncomm_ring, hn, neg_zero, smul_pow, one_pow, zero_sub, neg_inj] at he
    exact he
  apply le_antisymm
  · intro y hy
    have H : t^7 • y = B (F (h y)) := sub_eq_zero.mp hy
    exact ⟨(t^7)⁻¹ • F (h y), by rw [map_smul, ← H, inv_smul_smul₀ (pow_ne_zero _ ht)]⟩
  · rintro y ⟨x, rfl⟩
    apply sub_eq_zero.mpr
    change t^7 • B x = B ((F * (h.comp B)) x)
    rw [hp, LinearMap.smul_apply, Module.End.one_apply, map_smul]
