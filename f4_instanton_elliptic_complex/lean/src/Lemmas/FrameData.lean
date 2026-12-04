import Lemmas.AlbertCore
namespace F4InstantonComplex
noncomputable section
def ambientProj {k} (S : Submodule ℝ (Form k)) : Form k →ₗ[ℝ] Form k := S.subtype.comp (S.orthogonalProjectionOnto : Form k →ₗ[ℝ] S)
def frame2 : Form 2 →ₗ[ℝ] Form 2 where
  toFun w := ∑ p : IncTuple 2, (-4 * w p) • derivForm (eVec (p.1 0)) (eVec (p.1 1))
  map_add' x y := by simp [mul_add, add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum, smul_smul, mul_left_comm]
def frame3 : Form 3 →ₗ[ℝ] Form 3 := ∑ i : Fin 26, (wedge1 (k:=2) (eVec i)).comp (frame2.comp (LinearMap.adjoint (wedge1 (k:=2) (eVec i))))
def grade {k} (p : IncTuple k) : ℕ := ((List.ofFn p.val).map (fun i => if i.val < 2 then 0 else i.val+6)).foldl Nat.xor 0
abbrev blockIx (k : ℕ) (h : Fin 32) := {p : IncTuple k // grade p = h.val}
def blockMat {k} (h : Fin 32) (A : Form k →ₗ[ℝ] Form k) : Matrix (blockIx k h) (blockIx k h) ℝ := fun i j => A ((EuclideanSpace.equiv (IncTuple k) ℝ).symm (Pi.single j.val 1)) i.val
def formUnit {k} (j : IncTuple k) : Form k := (EuclideanSpace.equiv (IncTuple k) ℝ).symm (Pi.single j 1)
theorem formUnit_apply {k} (j p : IncTuple k) : formUnit j p = if p = j then 1 else 0 := by
  change (Pi.single j 1 : IncTuple k → ℝ) p = _
  exact Pi.single_apply ..
theorem frame2_column (j : IncTuple 2) : frame2 (formUnit j) = (-4:ℝ) • derivForm (eVec (j.1 0)) (eVec (j.1 1)) := by
  simp only [frame2, LinearMap.coe_mk, AddHom.coe_mk, formUnit_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ h; simp [h]
  · simp
end
end F4InstantonComplex
