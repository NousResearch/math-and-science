import Lemmas.ChartFrame
namespace E6InstantonComplex
private noncomputable def axisParam (w : Q2) : V →ₗ[ℝ] Form 3 where
  toFun x := wedge1 x (w : Form 2)
  map_add' x y := by ext t; simp [wedge1, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext t; simp [wedge1,Finset.mul_sum,mul_left_comm,mul_assoc]
private noncomputable def d2Param (w : Q2) : V →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp (axisParam w)
private lemma d2Param_eq (w : Q2) (x : V) : d2Param w x = d2 x w := rfl
private theorem contS {d : ℕ} {P : V → Module.End ℝ Q3} (h : IsHomogeneousPolySymbol d P) (u v : Q3) : Continuous (fun x => inner ℝ (P x u) v) := by
  obtain ⟨p,_,hp⟩ := h u v
  rw [funext hp]
  exact p.continuous_eval.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 54 => ℝ))
private theorem continuousPair {d : ℕ} {P : V → Module.End ℝ Q3} (h : IsHomogeneousPolySymbol d P) (w : Q2) (v : Q3) : Continuous (fun x => inner ℝ (P x (d2 x w)) v) := by
  classical
  let b := stdOrthonormalBasis ℝ Q3
  have expan (x : V) : inner ℝ (P x (d2 x w)) v = ∑ i, (b.repr (d2Param w x)) i * inner ℝ (P x (b i)) v := by
    rw [← d2Param_eq]
    conv_lhs => rw [← b.sum_repr (d2Param w x)]
    simp [map_sum, map_smul, sum_inner, real_inner_smul_left]
  rw [funext expan]
  exact continuous_finsetSum _ (fun i _ => ((PiLp.continuous_apply 2 _ i).comp (b.repr.continuous.comp (d2Param w).continuous_of_finiteDimensional)).mul (contS h (b i) v))
private lemma chart_add_step (k : Fin 27) (ξ u : V) (r : ℝ) : chartValue k (ξ + r • u) = chartValue k ξ + (r : ℂ) * chartValue k u := by
  unfold chartValue
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; push_cast; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring
private theorem chart_dense (k : Fin 27) (u : V) (hu : chartValue k u ≠ 0) : Dense {x | chartValue k x ≠ 0} := by
  intro x
  by_cases hx : chartValue k x ≠ 0
  · exact subset_closure hx
  simp only [ne_eq,not_not] at hx
  let f (r : ℝ) := x + r • u
  have cf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have he : Set.MapsTo f ({0}ᶜ : Set ℝ) {y | chartValue k y ≠ 0} := by
    intro r hr
    change r ≠ 0 at hr
    change chartValue k (x + r • u) ≠ 0
    rw [chart_add_step,hx,zero_add]; exact mul_ne_zero (by exact_mod_cast hr) hu
  have h0 := he.closure cf (show (0:ℝ) ∈ closure ({0}ᶜ : Set ℝ) from dense_compl_singleton (0:ℝ) 0)
  simpa [f] using h0
theorem chartWallExtension (k : Fin 27) (u : V) (hu : chartValue k u ≠ 0) {d : ℕ} (P : V → Module.End ℝ Q3) (hp : IsHomogeneousPolySymbol d P) (hl : ∀ x, chartValue k x ≠ 0 → (d2 x).range ≤ (P x).ker) (x : V) : (d2 x).range ≤ (P x).ker := by
  rintro _ ⟨w,rfl⟩
  apply (LinearMap.mem_ker).2
  apply ext_inner_right ℝ
  intro v
  have he : Set.EqOn (fun y => inner ℝ (P y (d2 y w)) v) (fun _ => (0:ℝ)) {y | chartValue k y ≠ 0} := by
    intro y hy
    have hz : P y (d2 y w) = 0 := hl y hy ⟨_,rfl⟩
    simp [hz]
  simpa using he.closure (continuousPair hp w v) continuous_const (chart_dense k u hu x)
end E6InstantonComplex
