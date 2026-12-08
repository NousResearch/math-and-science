import Lemmas.AxisTranslation
import Lemmas.AxisSkew
namespace E8So16InstantonComplex
private noncomputable def pv (i j : Fin 128) : Fin 2 → CV := csBasis ∘ ![i,j]
private theorem pv_neg (f : CAlt 2) (i j : Fin 128) : f (pv j i) = -f (pv i j) := by
  have he : pv j i = pv i j ∘ Equiv.swap (0:Fin 2) 1 := by funext l; fin_cases l <;> simp [pv,Function.comp_def]
  rw [he]; exact f.map_swap _ (by decide : (0:Fin 2) ≠ 1)
private def tup (i j : Fin 128) (h : i < j) : IncTuple 2 := ⟨![i,j], Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact h)⟩
private lemma upper (i j : Fin 128) (h : i < j) (g : Fin 120) : ((altCoords 2).symm (splitForm g)) (pv i j) = (symEntry g (splitMask i) (splitMask j) : ℂ) := by
  have hh := altCoords_eval 2 ((altCoords 2).symm (splitForm g)) (tup i j h)
  rw [LinearEquiv.apply_symm_apply] at hh
  exact hh.symm
private lemma both (i j : Fin 128) (hne : i ≠ j) (g : Fin 120) : ((altCoords 2).symm (splitForm g)) (pv i j) = (symEntry g (splitMask i) (splitMask j) : ℂ) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact upper i j h g
  · rw [pv_neg _ j i,upper j i h g,symEntry_skew g i j,Int.cast_neg]
private lemma pull_eval (m : Fin 128) (g : Fin 120) (t : IncTuple 2) : pullForms (xorChange m) 2 (splitForm g) t = ((altCoords 2).symm (splitForm g)) (pv (xorIdx m (t.1 0)) (xorIdx m (t.1 1))) := by
  change altCoords 2 (((altCoords 2).symm (splitForm g)).compLinearMap (xorChange m).toLinearMap) t = _
  rw [altCoords_eval,AlternatingMap.compLinearMap_apply]
  congr 1; funext l; fin_cases l <;> apply xorChange_basis
lemma xor_splitForm (m : Fin 128) (g : Fin 120) : ∃ (g' : Fin 120) (a : ℤ), pullForms (xorChange m) 2 (splitForm g) = (a : ℂ) • splitForm g' := by
  obtain ⟨g',a,h⟩ := symEntry_translate m g
  refine ⟨g',a,?_⟩; funext t
  have hn : xorIdx m (t.1 0) ≠ xorIdx m (t.1 1) := (xorPerm m).injective.ne (t.2.injective.ne (by decide : (0 : Fin 2) ≠ 1))
  rw [pull_eval,both _ _ hn g,h,Int.cast_mul]
  rfl
lemma xor_splitIdeal_two (m : Fin 128) : (splitIdeal 2).map (pullForms (xorChange m) 2).toLinearMap = splitIdeal 2 := by
  apply Submodule.eq_of_le_of_finrank_le
  · change (Submodule.span ℂ (Set.range splitForm)).map _ ≤ Submodule.span ℂ (Set.range splitForm)
    rw [Submodule.map_span]; apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    obtain ⟨g',a,h⟩ := xor_splitForm m g
    change pullForms (xorChange m) 2 (splitForm g) ∈ _
    rw [h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self g'))
  · exact ((pullForms (xorChange m) 2).finrank_map_eq (splitIdeal 2)).ge
theorem axis_symmetry (k : ℕ) (m : Fin 128) : splitRank k (axis m) = splitRank k (axis 0) := by
  simpa only [pullOne_xor_axis] using pullForms_rank k (xorChange m) (axis 0) (xor_splitIdeal_two m)
end E8So16InstantonComplex
