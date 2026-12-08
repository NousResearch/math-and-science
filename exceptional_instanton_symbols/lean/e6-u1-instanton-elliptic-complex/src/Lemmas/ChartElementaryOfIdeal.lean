import Lemmas.ChartAlbertInverse
import Lemmas.ChartBlockPair
namespace E6InstantonComplex
noncomputable section
private def nR (j : Fin 27) : Module.End ℝ ACoord := (1/96:ℝ) • chartPoly (chartSL j)
private def nB (j : Fin 27) : Module.End ℝ ACoord := (1/96:ℝ) • chartPoly (-chartSL j)
private lemma nRB (j : Fin 27) (hj : 11 ≤ j.val) (v : ACoord) : nR j (nB j v) = v := by
  have h := LinearMap.congr_fun (chartAlbert_inverse j hj) v
  change chartPoly (chartSL j) (chartPoly (-chartSL j) v) = (9216:ℕ) • v at h
  simp only [nR,nB,LinearMap.smul_apply,map_smul,h,smul_smul]
  rw [← Nat.cast_smul_eq_nsmul ℝ]; simp [smul_smul]; norm_num
/-- The actual normalized manuscript generator, extended as an automorphism of raw-coordinate columns. -/
def chartNormalized (j : Fin 27) (hj : 11 ≤ j.val) : ACoord ≃ₗ[ℝ] ACoord :=
  LinearEquiv.ofBijective (nR j) (let hs : Function.Surjective (nR j) := fun v => ⟨_,nRB j hj v⟩; ⟨LinearMap.injective_iff_surjective.mpr hs,hs⟩)
lemma chartNormalized_apply (j : Fin 27) (hj : 11 ≤ j.val) (v : ACoord) : chartNormalized j hj v = (1/96:ℝ) • chartR j v := by change (1/96:ℝ) • chartPoly (chartSL j) v = _; rw [chartPoly_apply]
lemma chartNormalized_symm (j : Fin 27) (hj : 11 ≤ j.val) (v : ACoord) : (chartNormalized j hj).symm v = (1/96:ℝ) • chartPoly (-chartSL j) v := by apply (chartNormalized j hj).injective; rw [LinearEquiv.apply_symm_apply]; exact (nRB j hj v).symm
/-- The only remaining condition is forward preservation of the actual frozen quadratic generators. -/
theorem chartElementary_of_ideal (j : Fin 27) (hj : 11 ≤ j.val) (h : ∀ w ∈ e6u1Subspace.baseChange ℂ, chartExteriorPull (chartBlockChange (chartNormalized j hj)) 2 w ∈ e6u1Subspace.baseChange ℂ) : HasElementaryPencilAction j := by
  obtain ⟨a,ha⟩ := chartActionOfQuadraticIdeal _ h
  refine ⟨a,fun v z => ?_⟩; rw [ha]
  apply chartBlock_pair; intro u; rw [chartNormalized_apply,smul_smul]; norm_num
end
end E6InstantonComplex
