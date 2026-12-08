import Lemmas.Data
namespace G2So4InstantonObstruction
noncomputable section
private def oneT (j : Fin 8) : IncTuple 1 := ⟨fun _ => j, fun a b h => by omega⟩
private theorem oneT_eta (t : IncTuple 1) : oneT (t.1 0) = t := by
  apply Subtype.ext
  funext k
  fin_cases k
  rfl
private def twoT (r s : Fin 8) (h : r < s) : IncTuple 2 := ⟨![r,s], Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact h)⟩
private theorem wedge_coord (i : Fin 8) (x : Form 1) (t : IncTuple 2) :
  wedge1 (stdBasis i) x t = (if t.1 0 = i then 1 else 0) * x (oneT (t.1 1)) - (if t.1 1 = i then 1 else 0) * x (oneT (t.1 0)) := by
  have h0 : (⟨t.1 ∘ Fin.succ, t.2.comp (Fin.strictMono_succ)⟩ : IncTuple 1) = oneT (t.1 1) := (oneT_eta _).symm
  have h1 : (⟨t.1 ∘ (1 : Fin 2).succAbove, t.2.comp (Fin.strictMono_succAbove _)⟩ : IncTuple 1) = oneT (t.1 0) := (oneT_eta _).symm
  by_cases a : t.1 0 = i <;> by_cases b : t.1 1 = i <;> simp [wedge1, stdBasis, Fin.sum_univ_two, a, b, h0, h1, sub_eq_add_neg]
private theorem wedge_zero (i : Fin 8) (hi : i = 0 ∨ i = 4) (x : Form 1) (hx : x ∈ LinearMap.ker (d1 (stdBasis i))) : wedge1 (stdBasis i) x = 0 := by
  have hp : wedge1 (stdBasis i) x ∈ (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).ker := hx
  rw [Submodule.ker_orthogonalProjectionOnto, Q2, Submodule.orthogonal_orthogonal] at hp
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
  -- These six entries avoid both 0 and 4, so the wedge vanishes on all of them.
  have coord (r s : Fin 8) (h : r < s) (hn : r ≠ 0 ∧ s ≠ 0 ∧ r ≠ 4 ∧ s ≠ 4) : ∑ g, c g * so4Entry g r s = 0 := by
    have hr : r ≠ i := by rcases hi with rfl|rfl <;> tauto
    have hs : s ≠ i := by rcases hi with rfl|rfl <;> tauto
    have ht := congrArg (fun z : Form 2 => z (twoT r s h)) hc
    change (∑ g, c g • so4Form g).ofLp (twoT r s h) = wedge1 (stdBasis i) x (twoT r s h) at ht
    rw [wedge_coord] at ht
    simpa [WithLp.ofLp_sum, Finset.sum_apply, twoT, hr, hs, so4Form] using ht
  have a := coord 1 2 (by decide) (by decide)
  have b := coord 1 3 (by decide) (by decide)
  have d := coord 5 6 (by decide) (by decide)
  have e := coord 5 7 (by decide) (by decide)
  have f := coord 2 3 (by decide) (by decide)
  have g := coord 6 7 (by decide) (by decide)
  norm_num [Fin.sum_univ_six, so4Entry, so4Upper] at a b d e f g
  have cc : ∀ j, c j = 0 := by
    intro j
    fin_cases j
    · change c 0 = 0; linarith only [a,d]
    · change c 1 = 0; linarith only [b,e]
    · change c 2 = 0; linarith only [f,g]
    · exact a
    · exact b
    · change c 5 = 0; linarith only [f,g]
  simpa [cc] using hc.symm
private def oneE (i : Fin 8) : Form 1 := (EuclideanSpace.equiv (IncTuple 1) ℝ).symm fun t => if t.1 0 = i then 1 else 0
private theorem rank_at (i : Fin 8) (hi : i = 0 ∨ i = 4) : Module.finrank ℝ (LinearMap.range (d1 (stdBasis i))) = 7 := by
  have hw : wedge1 (stdBasis i) (oneE i) = 0 := by
    apply PiLp.ext
    intro t
    change wedge1 (stdBasis i) (oneE i) t = 0
    rw [wedge_coord]
    by_cases a : t.1 0 = i <;> by_cases b : t.1 1 = i <;> simp [oneE, oneT, a, b]
  have hk : LinearMap.ker (d1 (stdBasis i)) = ℝ ∙ oneE i := by
    apply le_antisymm
    · intro x hx
      have hz := wedge_zero i hi x hx
      have vanish (j : Fin 8) (hj : j ≠ i) : x (oneT j) = 0 := by
        rcases lt_or_gt_of_ne hj with h|h
        · have hv := congrArg (fun z : Form 2 => z (twoT j i h)) hz
          change wedge1 (stdBasis i) x (twoT j i h) = 0 at hv
          simpa [wedge_coord, twoT, hj] using hv
        · have hv := congrArg (fun z : Form 2 => z (twoT i j h)) hz
          change wedge1 (stdBasis i) x (twoT i j h) = 0 at hv
          simpa [wedge_coord, twoT, hj] using hv
      refine Submodule.mem_span_singleton.mpr ⟨x (oneT i), ?_⟩
      apply PiLp.ext
      intro t
      obtain ⟨j, rfl⟩ : ∃ j, oneT j = t := ⟨_, oneT_eta t⟩
      by_cases hj : j = i
      · subst j; simp [oneE, oneT]
      · simpa [oneE, oneT, hj] using (vanish j hj).symm
    · apply Submodule.span_le.mpr
      intro v hv
      obtain rfl : v = oneE i := hv
      change Q2.orthogonalProjectionOnto (wedge1 (stdBasis i) (oneE i)) = 0
      rw [hw, map_zero]
  have hn : oneE i ≠ 0 := by
    intro h
    have h' := congrArg (fun z : Form 1 => z (oneT i)) h
    simp [oneE, oneT] at h'
  have hd : Module.finrank ℝ (Form 1) = 8 := by
    let e : IncTuple 1 ≃ Fin 8 := ⟨fun t => t.1 0, oneT, oneT_eta, fun _ => rfl⟩
    rw [finrank_euclideanSpace, Fintype.card_congr e, Fintype.card_fin]
  have hr := (d1 (stdBasis i)).finrank_range_add_finrank_ker
  rw [hk, finrank_span_singleton hn, hd] at hr
  omega

theorem firstRanks : Module.finrank ℝ (LinearMap.range (d1 (stdBasis 0))) = 7 ∧ Module.finrank ℝ (LinearMap.range (d1 (stdBasis 4))) = 7 := ⟨rank_at 0 (Or.inl rfl), rank_at 4 (Or.inr rfl)⟩
end
end G2So4InstantonObstruction
