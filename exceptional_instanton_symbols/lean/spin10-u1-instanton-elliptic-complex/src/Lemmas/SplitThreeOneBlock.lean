import Lemmas.SplitCompactBlock
import Lemmas.DeletedAxisCongr
namespace Spin10InstantonComplex
noncomputable section
private def full3 (q : Fin 32) (g : SG) : CF 3 := cwedge 2 (axis (q ^^^ baseXor g)) (splitColumn g)
private def space3 (q : Fin 32) := Submodule.span ℂ (Set.range (full3 q))
private theorem off3 (q : Fin 32) (g : SG) (t : IncTuple 3) (ht : rowXor t.val ≠ q) : full3 q g t = 0 := by
  let j := (compactColEquiv 0 q) g
  have hz : tailZ 1 j.val t = 0 := by by_contra hn; exact ht ((tailZ_xor_support 1 j.val t hn).trans j.property)
  change tailColumn 1 j.val t = 0
  rw [← tailZ_cast,hz,Int.cast_zero]
private theorem rank3 (q : Fin 32) : ((compactBlockZ 0 q).map (fun z : ℤ => (z : ℂ))).rank = Module.finrank ℂ (space3 q) := by
  let R : CF 3 →ₗ[ℂ] (CompactRow 2 q → ℂ) := LinearMap.pi (fun i => LinearMap.proj ((compactRowEquiv 2 q i).val))
  have he : ((compactBlockZ 0 q).map (fun z : ℤ => (z : ℂ))).col = R ∘ full3 q := by
    funext g i; exact tailZ_cast 1 _ _
  have ho {y : CF 3} (hy : y ∈ space3 q) (t : IncTuple 3) (ht : rowXor t.val ≠ q) : y t = 0 := by
    let L : CF 3 →ₗ[ℂ] ℂ := LinearMap.proj t
    have hl : space3 q ≤ L.ker := by apply Submodule.span_le.mpr; rintro _ ⟨g,rfl⟩; exact off3 q g t ht
    exact hl hy
  have inj : Function.Injective (R.domRestrict (space3 q)) := by
    intro x y h; apply Subtype.ext; funext t
    by_cases ht : rowXor t.val = q
    · let i := (compactRowEquiv 2 q).symm ⟨t,ht⟩
      have hi : (compactRowEquiv 2 q i).val = t := congrArg Subtype.val ((compactRowEquiv 2 q).apply_symm_apply ⟨t,ht⟩)
      have h' := congrFun h i
      change x.val (compactRowEquiv 2 q i).val = y.val (compactRowEquiv 2 q i).val at h'
      simpa only [hi] using h'
    · rw [ho x.2 t ht,ho y.2 t ht]
  rw [Matrix.rank_eq_finrank_span_cols]
  have hs : Submodule.span ℂ (Set.range ((compactBlockZ 0 q).map (fun z : ℤ => (z : ℂ))).col) = (space3 q).map R := by
    rw [he,space3,Submodule.map_span]; congr 1; exact Set.range_comp _ _
  rw [hs,← LinearMap.range_domRestrict]
  exact (LinearEquiv.ofInjective _ inj).finrank_eq.symm
private theorem space3_map (q : Fin 32) : (space3 0).map (tuplePull (delChange q) 3).toLinearMap = space3 q := by
  let E := tuplePull (delChange q) 3
  let s (g : SG) : ℂ := (delChar (delProfile g) q : ℤ)
  have hh (g : SG) : E (full3 0 g) = s g • full3 q g := by
    change tuplePull _ _ (cwedge 2 _ _) = _
    rw [tuplePull_cwedge,delCov_axis,delPull_column,map_smul,delXor_zero,Fin.xor_comm (baseXor g) q]; rfl
  have hs (g : SG) : s g ≠ 0 := by dsimp [s,delChar]; split_ifs <;> norm_num
  rw [space3,Submodule.map_span,← Set.range_comp E.toLinearMap (full3 0)]
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨g,rfl⟩; change E (full3 0 g) ∈ space3 q; rw [hh]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self g))
  · apply Submodule.span_le.mpr; rintro _ ⟨g,rfl⟩
    let S := Submodule.span ℂ (Set.range (E ∘ full3 0))
    have he : E (full3 0 g) ∈ S := Submodule.subset_span (Set.mem_range_self g)
    have hc := S.smul_mem (s g)⁻¹ he
    rw [hh,smul_smul,inv_mul_cancel₀ (hs g),one_smul] at hc; exact hc

theorem tailMatrix_three_one_block : ((tailMatrixZ 1).map (fun q : ℤ => (q : ℂ))).rank = 32 * ((compactBlockZ 0 0).map (fun q : ℤ => (q : ℂ))).rank := by
  have same (q : Fin 32) : ((compactBlockZ 0 q).map (fun z : ℤ => (z : ℂ))).rank = ((compactBlockZ 0 0).map (fun z : ℤ => (z : ℂ))).rank := by
    rw [rank3,rank3,← space3_map q]
    exact ((tuplePull (delChange q) 3).submoduleMap (space3 0)).finrank_eq.symm
  rw [show (1:ℕ) = 0+1 by rfl,tailMatrix_rank_compact]
  simp [same]
end
end Spin10InstantonComplex
