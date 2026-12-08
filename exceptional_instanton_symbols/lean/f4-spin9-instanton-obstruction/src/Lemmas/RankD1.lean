import Lemmas.SpinModel

namespace F4Spin9InstantonObstruction
noncomputable section

private def oneT (a : Fin 16) : IncTuple 1 :=
  ⟨fun _ => a, fun _ _ h => (not_lt_of_ge (Subsingleton.elim _ _).ge h).elim⟩

private theorem oneT_eta (t : IncTuple 1) : oneT (t.1 0) = t := by
  apply Subtype.ext
  funext i
  exact congrArg t.1 (Subsingleton.elim 0 i)

private def twoT (a b : Fin 16) (h : a < b) : IncTuple 2 :=
  ⟨![a, b], by rw [Fin.strictMono_iff_lt_succ]; intro i; fin_cases i; exact h⟩

private theorem wedge_at (ξ : V) (η : Form 1) (t : IncTuple 2) :
    (wedge1 ξ η) t = ξ (t.1 0) * η (oneT (t.1 1)) - ξ (t.1 1) * η (oneT (t.1 0)) := by
  change (∑ j : Fin 2, (-1 : ℝ) ^ j.val * ξ (t.1 j) * η ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩) = _
  rw [Fin.sum_univ_two]
  have h0 : (⟨t.1 ∘ (0 : Fin 2).succAbove, t.2.comp (Fin.strictMono_succAbove 0)⟩ : IncTuple 1) = oneT (t.1 1) := (oneT_eta _).symm
  have h1 : (⟨t.1 ∘ (1 : Fin 2).succAbove, t.2.comp (Fin.strictMono_succAbove 1)⟩ : IncTuple 1) = oneT (t.1 0) := (oneT_eta _).symm
  rw [h0, h1]
  simp [sub_eq_add_neg]

private theorem minor_zero (ξ : V) (η : Form 1) (hw : wedge1 ξ η = 0) (a b : Fin 16) :
    ξ a * η (oneT b) = ξ b * η (oneT a) := by
  have h (i j : Fin 16) (hij : i < j) : ξ i * η (oneT j) = ξ j * η (oneT i) := by
    have h' := congrArg (fun z : Form 2 => z (twoT i j hij)) hw
    apply sub_eq_zero.mp
    exact (wedge_at ξ η (twoT i j hij)).symm.trans h'
  rcases lt_trichotomy a b with ha|ha|ha
  · exact h a b ha
  · rw [ha]
  · exact (h b a ha).symm

private theorem one_dim : Module.finrank ℝ (Form 1) = 16 := by
  classical
  let e : IncTuple 1 ≃ Fin 16 := ⟨fun t => t.1 0, oneT, oneT_eta, fun _ => rfl⟩
  exact (finrank_euclideanSpace (𝕜 := ℝ) (ι := IncTuple 1)).trans ((Fintype.card_congr e).trans (Fintype.card_fin _))

theorem rankD1 (h : ∀ (ξ : V) (η : Form 1), wedge1 ξ η ∈ spin9Subspace → wedge1 ξ η = 0) :
    ∀ ξ : V, ξ ≠ 0 → Module.finrank ℝ (LinearMap.range (d1 ξ)) = 15 := by
  classical
  intro ξ hξ
  obtain ⟨a, ha⟩ : ∃ a : Fin 16, ξ a ≠ 0 := by
    by_contra! hn
    exact hξ (PiLp.ext fun i => hn i)
  let u : Form 1 := (EuclideanSpace.equiv (IncTuple 1) ℝ).symm fun t => ξ (t.1 0)
  have hu : u ≠ 0 := fun he => ha (congrArg (fun z : Form 1 => z (oneT a)) he)
  have proj (η : Form 1) : d1 ξ η = 0 ↔ wedge1 ξ η ∈ spin9Subspace := by
    change Q2.orthogonalProjectionOnto (wedge1 ξ η) = 0 ↔ _
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Q2, Submodule.orthogonal_orthogonal]
  have hu0 : d1 ξ u = 0 := by
    apply (proj u).2
    have hw : wedge1 ξ u = 0 := by
      apply PiLp.ext
      intro t
      rw [wedge_at]
      change ξ (t.1 0) * ξ (t.1 1) - ξ (t.1 1) * ξ (t.1 0) = 0
      ring
    rw [hw]
    exact spin9Subspace.zero_mem
  have hk : LinearMap.ker (d1 ξ) = Submodule.span ℝ ({u} : Set (Form 1)) := by
    ext η
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro he
      have hw := h ξ η ((proj η).1 he)
      refine ⟨η (oneT a) / ξ a, PiLp.ext fun t => ?_⟩
      change η (oneT a) / ξ a * ξ (t.1 0) = η t
      rw [div_mul_eq_mul_div, div_eq_iff ha]
      simpa only [oneT_eta, mul_comm] using (minor_zero ξ η hw a (t.1 0)).symm
    · rintro ⟨r, rfl⟩
      rw [map_smul, hu0, smul_zero]
  have hr := (d1 ξ).finrank_range_add_finrank_ker
  rw [hk, finrank_span_singleton hu, one_dim] at hr
  omega

end
end F4Spin9InstantonObstruction
