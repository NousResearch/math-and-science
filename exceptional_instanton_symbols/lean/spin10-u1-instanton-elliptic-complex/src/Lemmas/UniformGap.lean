import Lemmas.FrozenForms

namespace Spin10InstantonComplex

private noncomputable def gapA : V →ₗ[ℝ] Form 1 →ₗ[ℝ] Q2 where
  toFun := d1
  map_add' x y := by simp only [d1, (wedge_parameter (k := 1) x y 1).1, LinearMap.comp_add]
  map_smul' r x := by simp only [d1, (wedge_parameter (k := 1) x x r).2, LinearMap.comp_smul, RingHom.id_apply]

private noncomputable def gapB : V →ₗ[ℝ] Q2 →ₗ[ℝ] Q3 where
  toFun := d2
  map_add' x y := by simp only [d2, (wedge_parameter (k := 2) x y 1).1, LinearMap.comp_add, LinearMap.add_comp]
  map_smul' r x := by simp only [d2, (wedge_parameter (k := 2) x x r).2, LinearMap.comp_smul, LinearMap.smul_comp, RingHom.id_apply]

private theorem gap_unit (A : V →ₗ[ℝ] Form 1 →ₗ[ℝ] Q2) (B : V →ₗ[ℝ] Q2 →ₗ[ℝ] Q3)
    (h : ∀ x : V, x ≠ 0 → LinearMap.ker (B x) = LinearMap.range (A x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : V) (w : Q2), ‖x‖ = 1 → ‖w‖ = 1 →
      (∀ u : Form 1, inner ℝ (A x u) w = 0) → c ≤ ‖B x w‖^2 := by
  classical
  let S : Set (V × Q2) := (Metric.sphere (0 : V) 1 ×ˢ Metric.sphere (0 : Q2) 1) ∩
    ⋂ u : Form 1, {p : V × Q2 | inner ℝ (A p.1 u) p.2 = 0}
  have hS : ∀ p : V × Q2, p ∈ S ↔ ‖p.1‖ = 1 ∧ ‖p.2‖ = 1 ∧ ∀ u : Form 1, inner ℝ (A p.1 u) p.2 = 0 := by
    intro p
    simp only [S, Set.mem_inter_iff, Set.mem_prod, mem_sphere_zero_iff_norm, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]
  have hK : IsCompact S := by
    apply ((isCompact_sphere (0 : V) 1).prod (isCompact_sphere (0 : Q2) 1)).inter_right
    apply isClosed_iInter
    intro u
    apply isClosed_eq _ continuous_const
    exact (((A.toContinuousBilinearMap.continuous.comp continuous_fst).clm_apply continuous_const).inner continuous_snd)
  let f : V × Q2 → ℝ := fun p => ‖B p.1 p.2‖ ^ 2
  have hfc : Continuous f := ((B.toContinuousBilinearMap.continuous.comp continuous_fst).clm_apply continuous_snd).norm.pow 2
  by_cases hn : S.Nonempty
  · obtain ⟨p,hp,hm⟩ := hK.exists_isMinOn hn hfc.continuousOn
    obtain ⟨hx,hw,ho⟩ := (hS p).1 hp
    have hx0 : p.1 ≠ 0 := by intro hz; simp [hz] at hx
    have hBw : B p.1 p.2 ≠ 0 := by
      intro hz
      have hmker : p.2 ∈ LinearMap.ker (B p.1) := hz
      rw [h p.1 hx0] at hmker
      obtain ⟨u,hu⟩ := hmker
      have hh := ho u
      rw [hu, real_inner_self_eq_norm_sq, hw] at hh
      norm_num at hh
    refine ⟨f p, pow_pos (norm_pos_iff.mpr hBw) _, ?_⟩
    intro x w hx' hw' ho'
    exact (isMinOn_iff.mp hm) (x,w) ((hS _).2 ⟨hx',hw',ho'⟩)
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x w hx hw ho
    exact (hn ⟨(x,w), (hS _).2 ⟨hx,hw,ho⟩⟩).elim

private theorem gap_scale (A : V →ₗ[ℝ] Form 1 →ₗ[ℝ] Q2) (B : V →ₗ[ℝ] Q2 →ₗ[ℝ] Q3) (c : ℝ)
    (hc : ∀ (x : V) (w : Q2), ‖x‖ = 1 → ‖w‖ = 1 → (∀ u : Form 1, inner ℝ (A x u) w = 0) → c ≤ ‖B x w‖ ^ 2)
    (x : V) (w : Q2) (ho : w ∈ (LinearMap.range (A x))ᗮ) : c * ‖x‖ ^ 2 * ‖w‖ ^ 2 ≤ ‖B x w‖^2 := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hw : w = 0
  · simp [hw]
  let x' : V := ‖x‖⁻¹ • x
  let w' : Q2 := ‖w‖⁻¹ • w
  have hn := hc x' w' (norm_smul_inv_norm (𝕜 := ℝ) hx) (norm_smul_inv_norm (𝕜 := ℝ) hw) (by
    intro u
    have hw' : w' ∈ (LinearMap.range (A x))ᗮ := (LinearMap.range (A x))ᗮ.smul_mem _ ho
    have hwu : inner ℝ (A x u) w' = 0 := (Submodule.mem_orthogonal _ _).mp hw' _ ⟨u,rfl⟩
    rw [show x' = ‖x‖⁻¹ • x from rfl, map_smul, LinearMap.smul_apply, real_inner_smul_left, hwu, mul_zero])
  have hxx : ‖x‖ • x' = x := by rw [show x' = ‖x‖⁻¹ • x from rfl, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
  have hww : ‖w‖ • w' = w := by rw [show w' = ‖w‖⁻¹ • w from rfl, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw), one_smul]
  have he : ‖B x w‖ ^ 2 = ‖x‖^2 * ‖w‖^2 * ‖B x' w'‖^2 := by
    calc
      _ = ‖B (‖x‖ • x') (‖w‖ • w')‖ ^ 2 := by rw [hxx, hww]
      _ = _ := by simp only [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), mul_pow]; ring
  rw [he]
  calc
    _ = (‖x‖^2 * ‖w‖^2) * c := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

theorem uniform_gap (h : ∀ x : V, x ≠ 0 → LinearMap.ker (d2 x) = LinearMap.range (d1 x)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ →
      c * ‖ξ‖^2 * ‖ω‖^2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω := by
  obtain ⟨c,hc,hu⟩ := gap_unit gapA gapB h
  refine ⟨c,hc,?_⟩
  intro x w ho
  change _ ≤ inner ℝ ((LinearMap.adjoint (d2 x)) (d2 x w)) w
  rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  exact gap_scale gapA gapB c hu x w ho

end Spin10InstantonComplex
