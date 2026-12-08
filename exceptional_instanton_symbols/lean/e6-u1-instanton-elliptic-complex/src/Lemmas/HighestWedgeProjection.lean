import Lemmas.PencilTransport
namespace E6InstantonComplex
noncomputable section
def highestOneForm : V →ₗ[ℝ] Form 1 where
  toFun x := (EuclideanSpace.equiv _ ℝ).symm fun t : IncTuple 1 => x (t.val 0)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
private def highestWedgeReal (k : ℕ) : V →ₗ[ℝ] (Form k →ₗ[ℝ] Form (k+1)) where
  toFun x := wedge1 x
  map_add' _ _ := by ext w t; simp [wedge1, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by ext w t; simp [wedge1,Finset.mul_sum,mul_left_comm,mul_assoc]
def pencilWedge (k : ℕ) : PencilC V →ₗ[ℂ] (PencilC (Form k) →ₗ[ℂ] PencilC (Form (k+1))) := LinearMap.liftBaseChange ℂ ((LinearMap.baseChangeHom ℝ ℂ _ _).comp (highestWedgeReal k))
@[simp] theorem pencilWedge_real (k : ℕ) (x : V) : pencilWedge k (pencilReal x) = (wedge1 x).baseChange ℂ := by change LinearMap.liftBaseChange ℂ _ (TensorProduct.tmul ℝ (1:ℂ) x) = _; simp [highestWedgeReal]
def highestProjectTwo := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).baseChange ℂ
def highestProjectThree := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).baseChange ℂ
private lemma coveringReal (x : V) (w : Form 2) : d2 x (Q2.orthogonalProjectionOnto w) = Q3.orthogonalProjectionOnto (wedge1 x w) := by
  change Q3.orthogonalProjectionOnto (wedge1 x (Q2.starProjection w)) = _
  have hr : w - Q2.starProjection w ∈ e6u1Subspace := by simpa only [Q2,Submodule.orthogonal_orthogonal] using (Submodule.sub_starProjection_mem_orthogonal (K:=Q2) w)
  have hw : wedge1 x (w - Q2.starProjection w) ∈ W3 := Submodule.subset_span ⟨x, _,hr,rfl⟩
  have h : Q3.orthogonalProjectionOnto (wedge1 x (w-Q2.starProjection w)) = 0 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr (W3.le_orthogonal_orthogonal hw)
  rw [map_sub,map_sub,sub_eq_zero] at h; exact h.symm
/-- Frozen quotient comparison, for every complex covector and every raw two-form. -/
theorem highestWedgeProjection (z : PencilC V) (w : PencilC (Form 2)) : pencilD z (highestProjectTwo w) = highestProjectThree (pencilWedge 2 z w) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add,hx,hy]
  | tmul a x =>
    have hax : TensorProduct.tmul ℝ a x = a • pencilReal x := by change _ = a • TensorProduct.tmul ℝ (1:ℂ) x; rw [TensorProduct.smul_tmul']; simp
    rw [hax]; simp only [map_smul,LinearMap.smul_apply,pencilD_real,pencilWedge_real]
    congr 1
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => simp [map_add,hx,hy]
    | tmul b v => simp [highestProjectTwo,highestProjectThree,LinearMap.baseChange_tmul,coveringReal]
end
end E6InstantonComplex
