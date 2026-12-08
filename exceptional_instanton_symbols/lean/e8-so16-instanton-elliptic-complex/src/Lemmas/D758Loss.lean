import Lemmas.D758Minor
namespace E8So16InstantonComplex.D758
open QuarticSparse
set_option Elab.async false
private noncomputable abbrev AC := A.map (Int.cast : ℤ → ℂ)
private def incl (r : QuarticRow true w) : QuarticRow false w := ⟨r.val,Or.inl rfl,r.2.2⟩
private lemma zer (j : Fin 7) (r : QuarticRow true w) : AC (incl r) (cs j) = 0 := by
  have h : ∀ i, r.val.val i ≠ 0 := r.property.1.resolve_left (by decide)
  change (quarticEntryZ r.val 0 (bs j) (gs j) : ℂ) = 0
  simp [quarticEntryZ,pairAltZ,axisDeltaZ,h]
private noncomputable abbrev S := Submodule.span ℂ (Set.range AC.col)
private noncomputable abbrev D := LinearMap.funLeft ℂ ℂ incl
private lemma indep : LinearIndependent ℂ (fun j => AC.col (cs j)) := by
  apply Fintype.linearIndependent_iff.mpr; intro g hg i
  have he := congrFun hg (ts i)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
  have ev (j) : AC.col (cs j) (ts i) = ((if i=j then sgn i else 0 : ℤ) : ℂ) := congrArg (Int.cast : ℤ → ℂ) (diagonal7 i j)
  simp only [ev,apply_ite,Int.cast_zero,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true] at he
  have hn : sgn i ≠ 0 := by fin_cases i <;> decide
  exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast hn)
theorem loss_lower : qRank true w + 7 ≤ qRank false w := by
  let E := Submodule.span ℂ (Set.range (fun j => AC.col (cs j)))
  have dim : Module.finrank ℂ E = 7 := (finrank_span_eq_card indep).trans (Fintype.card_fin 7)
  have sub : E ≤ S ⊓ LinearMap.ker D := by
    apply Submodule.span_le.mpr; rintro _ ⟨j,rfl⟩; refine ⟨Submodule.subset_span ⟨cs j,rfl⟩,?_⟩; exact LinearMap.mem_ker.mpr (funext (zer j))
  have h := (D.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← Submodule.finrank_map_subtype_eq S,Submodule.map_comap_subtype] at h
  have im : S.map D = Submodule.span ℂ (Set.range ((quarticBlockZ true w).map (Int.cast : ℤ → ℂ)).col) := by
    rw [Submodule.map_span]; congr 1; ext f; constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩; exact ⟨j,rfl⟩
    · rintro ⟨j,rfl⟩; exact ⟨AC.col j,⟨j,rfl⟩,rfl⟩
  rw [im,← Matrix.rank_eq_finrank_span_cols] at h
  have le := Submodule.finrank_mono sub
  rw [dim] at le
  change (quarticBlockZ true w |>.map (Int.cast : ℤ → ℂ)).rank + 7 ≤ AC.rank
  rw [Matrix.rank_eq_finrank_span_cols AC]; exact (Nat.add_le_add_left le _).trans_eq h
end E8So16InstantonComplex.D758
