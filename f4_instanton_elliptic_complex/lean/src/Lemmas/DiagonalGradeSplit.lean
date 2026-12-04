import Lemmas.DiagonalPencilSupport
namespace F4InstantonComplex
noncomputable section
abbrev GradeVectors := (h : Fin 32) → blockIx 2 h → ℝ
private def pairGradeFin (p : IncTuple 2) : Fin 32 := ⟨grade p, by rw [FrameCert.grade_pair]; apply Nat.xor_lt_two_pow (n:=5) <;> unfold FrameCert.deg <;> split <;> omega⟩
def gradeSplit : Form 2 ≃ₗ[ℝ] GradeVectors where
  toFun x h p := x p.val
  invFun v := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun p => v (pairGradeFin p) ⟨p,rfl⟩
  left_inv x := rfl
  right_inv v := by funext h p; rcases p with ⟨p,e⟩; have z : pairGradeFin p = h := Fin.ext e; subst h; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
private theorem cutSum {D : Type*} [Fintype D] (g : D → ℕ) (f : D → ℝ) (h : ℕ) [Fintype {i // g i = h}] (hs : ∀ j, g j ≠ h → f j = 0) : (∑ j, f j) = ∑ j : {i // g i = h}, f j.val := by
  let S := Finset.univ.filter (fun j => g j = h)
  rw [← Finset.sum_subtype (p:=fun j => g j = h) S (by simp [S]) f]
  symm; apply Finset.sum_filter_of_ne; intro j _ hz; by_contra e; exact hz (hs j e)
private theorem specific (h : Fin 32) (f : IncTuple 2 → ℝ) (hs : ∀ j, grade j ≠ h.val → f j=0) : (∑ j, f j) = ∑ j : blockIx 2 h, f j.val := @cutSum (IncTuple 2) _ (@grade 2) f h.val (inferInstance : Fintype (blockIx 2 h)) hs
private theorem spec2 (s t : ℝ) (x : Form 2) (h : Fin 32) (p : blockIx 2 h) : pencil s t x p.val = ∑ j : blockIx 2 h, pencil s t (formUnit j.val) p.val * x j.val := (grade_entry_sum _ _ _).trans (specific h (fun j => pencil s t (formUnit j) p.val * x j) (fun j hj => by rw [pencil_cross_grade s t _ _ (by rw [p.property]; exact hj.symm),zero_mul]))
private theorem atom {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℝ) (x : I → ℝ) (i : I) : Matrix.toLin' A x i = ∑ j, A i j * x j := by rw [Matrix.toLin'_apply]; rfl
private theorem splitVec (x : Form 2) (h : Fin 32) : gradeSplit x h = fun j => x j.val := rfl
private theorem entry (A : Form 2 →ₗ[ℝ] Form 2) (h : Fin 32) (i j : blockIx 2 h) : blockMat h A i j = A (formUnit j.val) i.val := rfl
private theorem spec3 (A : Form 2 →ₗ[ℝ] Form 2) (x : Form 2) (h : Fin 32) (p : blockIx 2 h) : Matrix.toLin' (blockMat h A) (gradeSplit x h) p = ∑ j : blockIx 2 h, A (formUnit j.val) p.val * x j.val := by rw [atom,splitVec]; simp only [entry]
theorem pencil_split_apply (s t : ℝ) (x : Form 2) (h : Fin 32) : gradeSplit (pencil s t x) h = Matrix.toLin' (blockMat h (pencil s t)) (gradeSplit x h) := by
  funext i; exact (congrFun (splitVec (pencil s t x) h) i).trans ((spec2 s t x h i).trans (spec3 (pencil s t) x h i).symm)
theorem pencil_rank_sum (s t : ℝ) : Module.finrank ℝ (LinearMap.range (pencil s t)) = ∑ h : Fin 32, Module.finrank ℝ (LinearMap.range (Matrix.toLin' (blockMat h (pencil s t)))) := by
  classical
  let A := pencil s t
  let B (h : Fin 32) := Matrix.toLin' (blockMat h A)
  let f : A.range →ₗ[ℝ] ((h : Fin 32) → (B h).range) := {
    toFun := fun x h => ⟨gradeSplit x.val h, by obtain ⟨y,hy⟩ := x.property; exact ⟨gradeSplit y h, (pencil_split_apply s t y h).symm.trans (congrArg (fun z : Form 2 => gradeSplit z h) hy)⟩⟩
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y he; apply Subtype.ext; apply gradeSplit.injective; funext h; exact congrArg (fun v : (h : Fin 32) → (B h).range => (v h).val) he
  have sur : Function.Surjective f := by
    intro v; choose w hw using fun h => (v h).property
    let y := gradeSplit.symm w
    refine ⟨⟨A y,⟨y,rfl⟩⟩,?_⟩; funext h; apply Subtype.ext; change gradeSplit (pencil s t y) h = _
    rw [pencil_split_apply,show gradeSplit y = w from gradeSplit.apply_symm_apply w]; exact hw h
  exact (LinearEquiv.ofBijective f ⟨inj,sur⟩).finrank_eq.trans (Module.finrank_pi_fintype ℝ)
end
end F4InstantonComplex
