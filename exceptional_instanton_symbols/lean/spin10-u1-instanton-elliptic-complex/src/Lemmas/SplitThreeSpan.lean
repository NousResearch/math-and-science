import Lemmas.SplitThreeOneBlock
namespace Spin10InstantonComplex
private abbrev Gen3 := {p : Fin 10 × Fin 10 // p.1 < p.2}
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem up : ∀ r : CompactRow 2 0, (∑ g : Gen3, compactBlockZ 0 0 r (some g)) + 3 * compactBlockZ 0 0 r none = 0 := by decide +kernel
noncomputable section
private abbrev M := (compactBlockZ 0 0).map (fun q : ℤ => (q : ℂ))
theorem block3_span_spin : Submodule.span ℂ (Set.range M.col) = Submodule.span ℂ (Set.range (fun g : Gen3 => M.col (some g))) := by
  let S := Submodule.span ℂ (Set.range (fun g : Gen3 => M.col (some g)))
  have he : (∑ g : Gen3, M.col (some g)) + (3:ℂ) • M.col none = 0 := by
    funext r; simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    change (∑ g : Gen3, (compactBlockZ 0 0 r (some g) : ℂ)) + 3 * (compactBlockZ 0 0 r none : ℂ) = 0
    exact_mod_cast up r
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨(_|g),rfl⟩
    · change M.col none ∈ S
      have hsum : (∑ g : Gen3, M.col (some g)) ∈ S := S.sum_mem (fun g _ => Submodule.subset_span (Set.mem_range_self g))
      have hn : (3:ℂ) • M.col none ∈ S := (eq_neg_of_add_eq_zero_right he) ▸ S.neg_mem hsum
      have hh := S.smul_mem (3:ℂ)⁻¹ hn
      simpa only [smul_smul,inv_mul_cancel₀ (by norm_num : (3:ℂ) ≠ 0),one_smul] using hh
    · exact Submodule.subset_span (Set.mem_range_self g)
  · apply Submodule.span_mono; rintro _ ⟨g,rfl⟩; exact ⟨some g,rfl⟩
end
end Spin10InstantonComplex
