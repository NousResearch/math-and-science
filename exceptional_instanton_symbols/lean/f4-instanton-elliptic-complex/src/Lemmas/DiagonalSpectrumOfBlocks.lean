import Lemmas.DiagonalPencilAmbient
import Lemmas.DiagonalGradeSplit
import Lemmas.DiagonalLocalConsequences
namespace F4InstantonComplex
private theorem pencil_rank_d2 (s t : ℝ) (hf : (32 : ℝ) • frame3 - frame3.comp frame3 = (192 : ℝ) • ambientProj W3) : Module.finrank ℝ (LinearMap.range (pencil s t)) = Module.finrank ℝ (LinearMap.range (d2 (diagV s t))) := by
  let ξ := diagV s t
  let P : Form 2 →ₗ[ℝ] Q2 := Q2.orthogonalProjectionOnto
  have sur : LinearMap.range P = ⊤ := LinearMap.range_eq_top.mpr (fun x => ⟨x.val,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self x⟩)
  rw [pencil_ambient_factor s t hf,LinearMap.range_smul _ _ (by norm_num),LinearMap.range_comp,LinearMap.range_comp_of_range_eq_top _ sur]
  have e := (Submodule.equivMapOfInjective Q2.subtype Q2.subtype_injective (L2 ξ).range).finrank_eq
  have h := (L2 ξ).finrank_range_add_finrank_ker
  have k := (d2 ξ).finrank_range_add_finrank_ker
  rw [show (L2 ξ).ker = (d2 ξ).ker from LinearMap.ker_adjoint_comp_self _] at h
  change Module.finrank ℝ (Submodule.map Q2.subtype (L2 ξ).range) = Module.finrank ℝ (d2 ξ).range
  omega
theorem diagonal_spectrum_of_blocks (s t : ℝ) (hc : ∀ h, blockTest s t h) (hf : (32 : ℝ) • frame3 - frame3.comp frame3 = (192 : ℝ) • ambientProj W3) : (diagV s t ≠ 0 → Module.finrank ℝ (LinearMap.range (d2 (diagV s t))) = 248) ∧ ∀ μ, IsValue (diagV s t) μ → μ ≠ 0 → μ ∈ diagCandidates s t := by
  have H (h : Fin 32) := certificate_local_consequences s t h (hc h)
  constructor
  · intro hn; rw [← pencil_rank_d2 s t hf,pencil_rank_sum]
    calc
      _ = ∑ h : Fin 32, (if h.val=0 then 0 else 8 : ℕ) := Finset.sum_congr rfl (fun h _ => (H h).1 hn)
      _ = 248 := by decide
  · rintro μ ⟨w,hw,he⟩ hμ
    have eig : pencil s t w = (576*μ) • (w : Form 2) := by rw [pencil_ambient_factor s t hf]; simp [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,he,smul_smul]
    obtain ⟨h,hh⟩ : ∃ h : Fin 32, gradeSplit w.val h ≠ 0 := by
      by_contra! e; apply hw; apply Subtype.ext; apply gradeSplit.injective; ext1 h; exact (e h).trans (congrFun (map_zero gradeSplit) h).symm
    apply (H h).2 μ _ hh hμ
    rw [← Matrix.toLin'_apply,← pencil_split_apply,eig,map_smul]; rfl
end F4InstantonComplex
