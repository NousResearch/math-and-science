import Lemmas.RelLossTwoZero
namespace E8So16InstantonComplex.D764
open QuarticSparse
abbrev W : Weight 4 := deletedDecode8 7152786
private def c : QuarticFiber W := ⟨(⟨(0,64),by decide⟩,119),by decide +kernel⟩
private def t : IncTuple 4 := ⟨![0,64,79,80], Fin.strictMono_iff_lt_succ.mpr (by decide)⟩
private def r : QuarticRow false W := ⟨t,Or.inl rfl,by decide +kernel⟩
private lemma miss (s : QuarticRow true W) : quarticBlockZ true W s c = 0 := by
  have h := s.2.1.resolve_left (by decide)
  have z (i : Fin 4) : axisDeltaZ 0 (s.1.1 i) = 0 := by simp [axisDeltaZ,h i]
  change quarticEntryZ s.1 0 64 119 = 0
  simp [quarticEntryZ,pairAltZ,z]
private theorem hit : quarticBlockZ false W r c = -1 := by decide +kernel
theorem drop : qRank true W < qRank false W := by
  classical
  let A (d : Bool) := ((quarticBlockZ d W).map (Int.cast : ℤ → ℂ)).transpose
  let S (d : Bool) := Submodule.span ℂ (Set.range (A d).col)
  have dims (d : Bool) : qRank d W = Module.finrank ℂ (S d) := (Matrix.rank_transpose _).symm.trans (Matrix.rank_eq_finrank_span_cols _)
  rw [dims,dims]; apply Submodule.finrank_lt_finrank_of_lt; apply lt_of_le_of_ne
  · apply Submodule.span_le.mpr; rintro _ ⟨s,rfl⟩
    exact Submodule.subset_span ⟨(⟨s.1,Or.inl rfl,s.2.2⟩ : QuarticRow false W),rfl⟩
  · intro he
    let K := LinearMap.ker (LinearMap.proj c : (QuarticFiber W → ℂ) →ₗ[ℂ] ℂ)
    have hK : S true ≤ K := by apply Submodule.span_le.mpr; rintro _ ⟨s,rfl⟩; change (quarticBlockZ true W s c : ℂ) = 0; simp [miss]
    have hv : (A false).col r ∈ S false := Submodule.subset_span ⟨r,rfl⟩
    rw [← he] at hv; have hz := hK hv; change (quarticBlockZ false W r c : ℂ) = 0 at hz; rw [hit] at hz; norm_num at hz
end E8So16InstantonComplex.D764
