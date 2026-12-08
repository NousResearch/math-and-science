import Lemmas.Frozen
namespace E6InstantonComplex
noncomputable section
abbrev CIndex := Fin (Module.finrank ℝ Q3)
abbrev RowField := Q3 →ₗ[ℝ] (CIndex → ℂ)
def RowPoly (d : ℕ) (K : V → RowField) : Prop := ∀ u i, ∃ p : MvPolynomial (Fin 54) ℂ, p.IsHomogeneous d ∧ ∀ x : V, K x u i = MvPolynomial.eval (fun j => (x j : ℂ)) p
private theorem coeffPart {d : ℕ} (p : MvPolynomial (Fin 54) ℂ) (h : p.IsHomogeneous d) (L : ℂ →ₗ[ℝ] ℝ) : ∃ q : MvPolynomial (Fin 54) ℝ, q.IsHomogeneous d ∧ ∀ x : V, L (MvPolynomial.eval (fun i => (x i : ℂ)) p) = MvPolynomial.eval (fun i => x i) q := by
  classical
  refine ⟨∑ m ∈ p.support, MvPolynomial.monomial m (L (p.coeff m)), ?_, ?_⟩
  · apply MvPolynomial.IsHomogeneous.sum
    intro m hm
    exact MvPolynomial.isHomogeneous_monomial _ (h.degree_eq_sum_deg_support hm).symm
  · intro x
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial]
    apply Finset.sum_congr rfl
    intro m _
    let r : ℝ := m.prod fun i n => x i ^ n
    have e : (m.prod fun i n => (x i : ℂ)^n) = (r : ℂ) := by simp only [r,Finsupp.prod, Complex.ofReal_prod,Complex.ofReal_pow]
    rw [e,mul_comm, ← Complex.real_smul, map_smul]; change r * _ = _ * r; ring
private def splitRow (L : ℂ →ₗ[ℝ] ℝ) (K : RowField) : Module.End ℝ Q3 := let b := stdOrthonormalBasis ℝ Q3; ∑ i, (L.comp ((LinearMap.proj i).comp K)).smulRight (b i)
private lemma splitRow_apply (L : ℂ →ₗ[ℝ] ℝ) (K : RowField) (u : Q3) : splitRow L K u = ∑ i, L (K u i) • (stdOrthonormalBasis ℝ Q3) i := by simp [splitRow, LinearMap.sum_apply]
private lemma splitRow_zero_iff (L : ℂ →ₗ[ℝ] ℝ) (K : RowField) (u : Q3) : splitRow L K u = 0 ↔ ∀ i, L (K u i) = 0 := by
  constructor
  · intro h i
    rw [splitRow_apply] at h
    have hi := (stdOrthonormalBasis ℝ Q3).orthonormal.inner_right_sum (fun j => L (K u j)) (Finset.mem_univ i)
    rw [h,inner_zero_right] at hi
    exact hi.symm
  · intro h; simp [splitRow_apply,h]
private theorem partHom {d : ℕ} (K : V → RowField) (hk : RowPoly d K) (L : ℂ →ₗ[ℝ] ℝ) : IsHomogeneousPolySymbol d (fun x => splitRow L (K x)) := by
  classical
  intro u v
  have parts (i : CIndex) : ∃ q : MvPolynomial (Fin 54) ℝ, q.IsHomogeneous d ∧ ∀ x : V, L (K x u i) = MvPolynomial.eval (fun j => x j) q := by
    obtain ⟨p,hp,he⟩ := hk u i
    obtain ⟨q,hq,hw⟩ := coeffPart p hp L
    exact ⟨q,hq,fun x => by rw [he x, hw x]⟩
  choose q hq he using parts
  let b := stdOrthonormalBasis ℝ Q3
  refine ⟨∑ i, q i * MvPolynomial.C (inner ℝ (b i) v), ?_, ?_⟩
  · apply MvPolynomial.IsHomogeneous.sum; intro i _; simpa using (hq i).mul (MvPolynomial.isHomogeneous_C _ (inner ℝ (b i) v))
  · intro x; simp [splitRow_apply,b,sum_inner,real_inner_smul_left,he]
theorem realRowDescent {d : ℕ} (K : V → RowField) (hk : RowPoly d K) : ∃ P : Fin 2 → V → Module.End ℝ Q3, (∀ a, IsHomogeneousPolySymbol d (P a)) ∧ ∀ x, (⨅ a, (P a x).ker) = (K x).ker := by
  let L : Fin 2 → ℂ →ₗ[ℝ] ℝ := ![Complex.reLm,Complex.imLm]
  refine ⟨fun a x => splitRow (L a) (K x),fun a => partHom K hk (L a),?_⟩
  intro x; ext u
  simp only [Submodule.mem_iInf,LinearMap.mem_ker,splitRow_zero_iff]
  constructor
  · intro h; funext i; exact Complex.ext (h 0 i) (h 1 i)
  · intro h a i; rw [h]; simp
end
end E6InstantonComplex
