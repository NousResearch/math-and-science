import Lemmas.AxisRankMatrix
namespace Spin10InstantonComplex
noncomputable section
private def prodRow (i j : Fin 16) : IncTuple 2 :=
  ⟨![⟨i.val,by omega⟩,⟨j.val+16,by omega⟩], Fin.strictMono_iff_lt_succ.mpr (by intro a; fin_cases a; change i.val < j.val+16; omega)⟩
private def hit (g : SG) (j : Fin 16) : Fin 16 := g.elim j (fun p => evenIdx16 (applyGamma p.1.1 (applyGamma p.1.2 (evenBit5 j)).1).1)
private def row (g : SG) (j : Fin 16) := prodRow (hit g j) j
private def gram (g h : SG) : ℤ := ∑ j : Fin 16, baseZ g (row g j) * baseZ h (row g j)
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem grams : ∀ g h : SG, gram g h = if g = h then 16 else 0 := by decide +kernel
private def ev (g : SG) : CF 2 →ₗ[ℂ] ℂ := ∑ j : Fin 16, (baseZ g (row g j) : ℂ) • LinearMap.proj (row g j)
private theorem ev_col (g h : SG) : ev g (splitColumn h) = (gram g h : ℂ) := by
  simp [ev,gram,← baseZ_cast]
private theorem indep : LinearIndependent ℂ splitColumn := by
  rw [Fintype.linearIndependent_iff]
  intro x hx a
  have hz := congrArg (ev a) hx
  simp only [map_sum,map_smul,map_zero,ev_col,grams] at hz
  simpa [mul_ite,smul_eq_mul] using hz
 theorem tailMatrix_rank_two : ((tailMatrixZ 0).map (fun q : ℤ => (q : ℂ))).rank = 46 := by
  rw [← splitTail_finrank_matrix,splitTail_span_columns]
  change Module.finrank ℂ (Submodule.span ℂ (Set.range splitColumn)) = 46
  rw [finrank_span_eq_card indep]
  decide
end
end Spin10InstantonComplex
