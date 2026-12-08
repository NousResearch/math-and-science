import Lemmas.RealRowDescent
import Lemmas.ChartFrame
import Lemmas.NilpotentChart
namespace E6InstantonComplex
noncomputable section
abbrev coordV (I : Type*) := I → ℂ
private def hfun (d : ℕ) (f : V → ℂ) : Prop := ∃ p : MvPolynomial (Fin 54) ℂ, p.IsHomogeneous d ∧ ∀ x : V, f x = MvPolynomial.eval (fun i => (x i : ℂ)) p
private lemma hcst (a : ℂ) : hfun 0 (fun _ => a) := ⟨_,MvPolynomial.isHomogeneous_C _ a,by simp⟩
private lemma hlin (L : V →ₗ[ℝ] ℂ) : hfun 1 L := by
  refine ⟨∑ i, MvPolynomial.C (L (eVec i)) * MvPolynomial.X i, MvPolynomial.IsHomogeneous.sum _ _ _ (fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ _),?_⟩
  intro x
  have expan : (∑ i, x i • eVec i) = x := by ext j; simp [eVec, Pi.single_apply, Finset.sum_apply]
  conv_lhs => rw [← expan]
  simp [map_sum,map_smul,Complex.real_smul,mul_comm]
private lemma hmul {d e : ℕ} {f g : V → ℂ} (h : hfun d f) (j : hfun e g) : hfun (d+e) (fun x => f x * g x) := by obtain ⟨p,hp,he⟩ := h; obtain ⟨q,hq,hw⟩ := j; exact ⟨p*q,hp.mul hq,by simp [he,hw]⟩
private lemma hsub {d : ℕ} {f g : V → ℂ} (h : hfun d f) (j : hfun d g) : hfun d (fun x => f x - g x) := by obtain ⟨p,hp,he⟩ := h; obtain ⟨q,hq,hw⟩ := j; exact ⟨p-q,hp.sub hq,by simp [he,hw]⟩
private lemma hpow {f : V → ℂ} (h : hfun 1 f) (n : ℕ) : hfun n (fun x => (f x)^n) := by obtain ⟨p,hp,he⟩ := h; exact ⟨p^n,by simpa using hp.pow n,by simp [he]⟩
private lemma hsum {I : Type*} (s : Finset I) {d : ℕ} (f : I → V → ℂ) (h : ∀ i ∈ s, hfun d (f i)) : hfun d (fun x => ∑ i ∈ s, f i x) := by
  classical
  let p i := if hi : i ∈ s then (h i hi).choose else 0
  refine ⟨∑ i ∈ s, p i,MvPolynomial.IsHomogeneous.sum _ _ _ (fun i hi => by simpa [p,hi] using (h i hi).choose_spec.1),?_⟩
  intro x; rw [map_sum]; apply Finset.sum_congr rfl; intro i hi; simpa [p,hi] using (h i hi).choose_spec.2 x
private lemma linAct {I J : Type*} [Fintype I] (B : V →ₗ[ℝ] (coordV I →ₗ[ℂ] coordV J)) {d : ℕ} (f : V → coordV I) (hf : ∀ i, hfun d (fun x => f x i)) (j : J) : hfun (d+1) (fun x => B x (f x) j) := by
  classical
  let a (i : I) : V →ₗ[ℝ] ℂ := { toFun := fun x => B x (Pi.single i 1) j, map_add' := by intros; simp, map_smul' := by intros; simp }
  have he (x : V) : B x (f x) j = ∑ i, f x i * a i x := by
    have H : (∑ i, f x i • (Pi.single i 1 : coordV I)) = f x := by ext k; simp [Pi.single_apply,Finset.sum_apply]
    conv_lhs => rw [← H]
    simp [map_sum,map_smul,Finset.sum_apply,a]
  rw [funext he]
  exact hsum _ _ (fun i _ => hmul (hf i) (hlin (a i)))
private lemma nilAct {I : Type*} [Fintype I] (N : V →ₗ[ℝ] Module.End ℂ (coordV I)) (w : coordV I) (j : ℕ) (i : I) : hfun j (fun x => ((N x)^j) w i) := by
  induction j generalizing i with
  | zero => simpa using hcst (w i)
  | succ j ih => simpa [pow_succ',Module.End.mul_apply] using linAct N (fun x => ((N x)^j) w) ih i
private def tForm (k : Fin 27) : V →ₗ[ℝ] ℂ where
  toFun := chartValue k
  map_add' x y := by unfold chartValue; rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; push_cast; simp only [PiLp.add_apply,Complex.ofReal_add]; ring
  map_smul' c x := by change _ = (c:ℂ) * _; unfold chartValue; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; push_cast; simp only [PiLp.smul_apply, smul_eq_mul,Complex.ofReal_mul]; ring
abbrev UChart := coordV (Fin 1299)
abbrev YChart := coordV CIndex
structure PencilData (k : Fin 27) where
  B : V →ₗ[ℝ] (UChart →ₗ[ℂ] YChart)
  N : V →ₗ[ℝ] Module.End ℂ UChart
  h : YChart →ₗ[ℂ] UChart
  embed : Q3 →ₗ[ℝ] YChart
  nil7 : ∀ x, (N x)^7 = 0
  split : ∀ x, h.comp (B x) = chartValue k x • LinearMap.id + N x
  image : ∀ x, chartValue k x ≠ 0 → ∀ u, embed u ∈ (B x).range ↔ u ∈ (d2 x).range
private def geoF (t : ℂ) (N : Module.End ℂ UChart) : Module.End ℂ UChart := ∑ j ∈ Finset.range 7, ((-1 : ℂ)^j * t^(6-j)) • N^j
private def chartK {k} (p : PencilData k) (x : V) : Module.End ℂ YChart := chartValue k x ^ 7 • LinearMap.id - ((p.B x).comp (geoF (chartValue k x) (p.N x))).comp p.h
private def rowK {k} (p : PencilData k) (x : V) : RowField := ((chartK p x).restrictScalars ℝ).comp p.embed
private lemma chartK_eval {k} (p : PencilData k) (x : V) (w : YChart) (i : CIndex) : chartK p x w i = chartValue k x ^7 * w i - ∑ j ∈ Finset.range 7, ((-1:ℂ)^j * chartValue k x ^(6-j)) * (p.B x (((p.N x)^j) (p.h w))) i := by
  simp [chartK,geoF,Finset.sum_apply]
private lemma rowK_poly {k} (p : PencilData k) : RowPoly 7 (rowK p) := by
  intro u i
  change hfun 7 (fun x => chartK p x (p.embed u) i)
  have ht : hfun 1 (chartValue k) := hlin (tForm k)
  have lhs : hfun 7 (fun x => (chartValue k x)^7 * p.embed u i) := by simpa using hmul (hpow ht 7) (hcst (p.embed u i))
  simp_rw [chartK_eval]
  apply hsub lhs
  apply hsum
  intro j hj
  have hb := linAct p.B (fun x => ((p.N x)^j) (p.h (p.embed u))) (nilAct p.N (p.h (p.embed u)) j) i
  have ht' := hmul (hcst ((-1:ℂ)^j)) (hpow ht (6-j))
  convert hmul ht' hb using 1; have := Finset.mem_range.mp hj; omega
theorem rowsOfPencil {k : Fin 27} (p : PencilData k) : ∃ K : V → RowField, RowPoly 7 K ∧ ∀ x, chartValue k x ≠ 0 → (K x).ker = (d2 x).range := by
  refine ⟨rowK p,rowK_poly p,?_⟩
  intro x hx
  have he : (chartK p x).ker = (p.B x).range := nilChartKernel _ _ _ hx _ (p.nil7 x) (p.split x)
  ext u
  change p.embed u ∈ (chartK p x).ker ↔ _
  rw [he]; exact p.image x hx u
end
end E6InstantonComplex
