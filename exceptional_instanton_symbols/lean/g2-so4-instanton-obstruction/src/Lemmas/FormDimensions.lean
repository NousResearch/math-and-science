import Lemmas.Data

namespace G2So4InstantonObstruction

private noncomputable def tupleFinsetEquiv (k : ℕ) :
    IncTuple k ≃ {s : Finset (Fin 8) // s.card = k} where
  toFun t := ⟨Finset.univ.image t.val, by
    rw [Finset.card_image_of_injective _ t.property.injective]; simp⟩
  invFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  left_inv t := by
    apply Subtype.ext
    apply StrictMono.eq_of_range_eq (OrderEmbedding.strictMono _) t.property
    rw [Finset.range_orderEmbOfFin]
    simp
  right_inv s := Subtype.ext (Finset.image_orderEmbOfFin_univ _ _)

private theorem dimF (k : ℕ) : Module.finrank ℝ (Form k) = Nat.choose 8 k := by
  classical
  calc
    _ = Fintype.card (IncTuple k) := finrank_euclideanSpace
    _ = _ := (Fintype.card_congr (tupleFinsetEquiv k)).trans (by simp [Fintype.card_finset_len])

private theorem so4FormsIndependent : LinearIndependent ℝ so4Form := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have atPair (a b : Fin 8) (hab : a < b) : ∑ j : Fin 6, c j * so4Entry j a b = 0 := by
    let t : IncTuple 2 := ⟨![a,b], by apply Fin.strictMono_iff_lt_succ.mpr; intro i; fin_cases i; exact hab⟩
    have ht := congrArg (fun x : Form 2 => x t) hc
    simpa [t, so4Form, Fin.sum_univ_six] using ht
  have h03 := atPair 0 3 (by decide)
  have h02 := atPair 0 2 (by decide)
  have h47 := atPair 4 7 (by decide)
  have h46 := atPair 4 6 (by decide)
  have h01 := atPair 0 1 (by decide)
  have h23 := atPair 2 3 (by decide)
  norm_num [Fin.sum_univ_six, so4Entry, so4Upper] at h03 h02 h47 h46 h01 h23
  intro i
  fin_cases i
  · change c 0 = 0; linarith only [h03, h47]
  · change c 1 = 0; linarith only [h02, h46]
  · change c 2 = 0; linarith only [h01, h23]
  · exact h03
  · exact h02
  · change c 5 = 0; linarith only [h01, h23]

theorem formDimensions : Module.finrank ℝ so4Subspace = 6 ∧
    Module.finrank ℝ Q2 = 22 ∧ Module.finrank ℝ (Form 3) = 56 := by
  have hS : Module.finrank ℝ so4Subspace = 6 := by
    unfold so4Subspace
    rw [finrank_span_eq_card so4FormsIndependent, Fintype.card_fin]
  have hF : Module.finrank ℝ (Form 2) = 28 := dimF 2
  refine ⟨hS, ?_, dimF 3⟩
  have h := so4Subspace.finrank_add_finrank_orthogonal
  change Module.finrank ℝ so4Subspace + Module.finrank ℝ Q2 = Module.finrank ℝ (Form 2) at h
  omega

end G2So4InstantonObstruction
