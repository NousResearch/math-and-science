import Mathlib
private theorem sbEN {U : Type} [Fintype U] (v : EuclideanSpace ℝ U) : ∑ u, (v u)^2 = ‖v‖^2 := by simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
set_option maxHeartbeats 600000 in
theorem sb_rank_trace {U V : Type} [Fintype U] [Fintype V] (S P : Matrix U V ℝ) {b : ℝ} (hb : 0 < b) (hop : ∀ v : V → ℝ, b * (∑ u, (P.mulVec v u)^2) ≤ ∑ j, (v j)^2) : b*(∑ u, ∑ v, S u v * P u v)^2 ≤ (S.rank:ℝ)*(∑ u, ∑ v, (S u v)^2) := by
  classical
  let T := (EuclideanSpace.equiv U ℝ).symm.toLinearEquiv.toLinearMap
  let L := (Submodule.span ℝ (Set.range S.col)).map T
  have hdim : Module.finrank ℝ L ≤ S.rank := by rw [Matrix.rank_eq_finrank_span_cols S]; exact Submodule.finrank_map_le _ _
  let C (v : V) : L := ⟨T (S.col v), Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self v))⟩
  let E := stdOrthonormalBasis ℝ L
  let e (i : Fin (Module.finrank ℝ L)) := ((E i : L) : EuclideanSpace ℝ U).ofLp
  let w (i : Fin (Module.finrank ℝ L)) (v : V) := (E.repr (C v)) i
  have hS (u : U) (v : V) : S u v = ∑ i, w i v * e i u := by
    change (C v).val.ofLp u = ∑ i, (E.repr (C v)).ofLp i * (E i).val.ofLp u
    have H := congrArg (fun z : L => (z.val.ofLp u)) (E.sum_repr (C v))
    simpa only [Submodule.coe_sum, WithLp.ofLp_sum, Finset.sum_apply, Submodule.coe_smul, PiLp.smul_apply, smul_eq_mul] using H.symm
  have he (i) : ∑ u, (e i u)^2 = 1 := by
    calc _ = ‖(E i : EuclideanSpace ℝ U)‖^2 := sbEN _
         _ = 1 := by rw [Submodule.norm_coe, E.orthonormal.norm_eq_one]; norm_num
  have hw (v) : ∑ i, (w i v)^2 = ∑ u, (S u v)^2 := by
    calc _ = ‖E.repr (C v)‖^2 := sbEN _
         _ = ‖(C v : EuclideanSpace ℝ U)‖^2 := by rw [E.repr.norm_map, Submodule.norm_coe]
         _ = _ := (sbEN _).symm
  let a := fun i => ∑ u, e i u * P.mulVec (w i) u
  have ha (i) : b*(a i)^2 ≤ ∑ v, (w i v)^2 := by
    have H := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (e i) (P.mulVec (w i))
    rw [he, one_mul] at H
    exact (mul_le_mul_of_nonneg_left H hb.le).trans (hop _)
  have hcross : ∑ u, ∑ v, S u v * P u v = ∑ i, a i := by
    simp only [hS, a, Finset.sum_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
    calc (∑ u, ∑ v, ∑ i, w i v * e i u * P u v) = ∑ u, ∑ i, ∑ v, w i v * e i u * P u v := by apply Finset.sum_congr rfl; intro u _; rw [Finset.sum_comm]
         _ = ∑ i, ∑ u, ∑ v, e i u*(P u v * w i v) := by
           rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro u _; apply Finset.sum_congr rfl; intro v _; ring
  rw [hcross]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (Module.finrank ℝ L) => (1:ℝ)) a
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hsum : b*(∑ i, (a i)^2) ≤ ∑ u, ∑ v, (S u v)^2 := by
    rw [Finset.mul_sum]; calc _ ≤ ∑ i, ∑ v, (w i v)^2 := Finset.sum_le_sum fun i _ => ha i
                              _ = _ := by rw [Finset.sum_comm]; simp_rw [hw]; rw [Finset.sum_comm]
  calc _ ≤ b*((Module.finrank ℝ L:ℝ)*∑ i, (a i)^2) := mul_le_mul_of_nonneg_left hcs hb.le
       _ = (Module.finrank ℝ L:ℝ)*(b*∑ i, (a i)^2) := by ring
       _ ≤ (Module.finrank ℝ L:ℝ)*(∑ u, ∑ v, (S u v)^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
       _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hdim) (by positivity)
