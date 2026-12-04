import Lemmas.DiagonalSliceEntry
namespace F4InstantonComplex.FrameCert.Diag
set_option maxHeartbeats 60000
attribute [local irreducible] frame3 wedge1
private noncomputable def term (D : Form 3 →ₗ[ℝ] Form 3) (l m : Fin 2) (i j : IncTuple 2) : ℝ := LinearMap.adjoint (unitW l) (D (unitW m (formUnit j))) i
private noncomputable def sand (D : Form 3 →ₗ[ℝ] Form 3) (t : ℝ) : Form 2 →ₗ[ℝ] Form 2 := let E := wedge1 (k:=2) (diagV 1 t); (3:ℝ) • (LinearMap.adjoint E).comp (D.comp E)
private theorem pencilSand (t : ℝ) : pencil 1 t = sand comp3 t := rfl
private theorem expansion (U W : Form 2 →ₗ[ℝ] Form 3) (D : Form 3 →ₗ[ℝ] Form 3) (x : Form 2) (i : IncTuple 2) (r : ℝ) : LinearMap.adjoint (U+r•W) (D ((U+r•W) x)) i = LinearMap.adjoint U (D (U x)) i + r * LinearMap.adjoint U (D (W x)) i + r * LinearMap.adjoint W (D (U x)) i + r^2 * LinearMap.adjoint W (D (W x)) i := by simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
private theorem diagExp (D : Form 3 →ₗ[ℝ] Form 3) (t : ℝ) (x : Form 2) (i : IncTuple 2) : let S := fun l m : Fin 2 => LinearMap.adjoint (unitW l) (D (unitW m x)) i; LinearMap.adjoint (wedge1 (k:=2) (diagV 1 t)) (D (wedge1 (diagV 1 t) x)) i = S 0 0 + (Real.sqrt 3*t)*S 0 1 + (Real.sqrt 3*t)*S 1 0 + (Real.sqrt 3*t)^2*S 1 1 := by
  have a0 : axis 0 = 0 := rfl
  have a1 : axis 1 = 1 := rfl
  simp only [unitW,a0,a1]; rw [diag_wedge_linear,one_smul]; exact expansion _ _ _ _ _ _
private theorem blockSand (D : Form 3 →ₗ[ℝ] Form 3) (t : ℝ) (h : Fin 32) (i j : blockIx 2 h) : blockMat h (sand D t) i j = 3 * LinearMap.adjoint (wedge1 (k:=2) (diagV 1 t)) (D (wedge1 (diagV 1 t) (formUnit j.val))) i.val := rfl
private theorem pentryG (D : Form 3 →ₗ[ℝ] Form 3) (h : Fin 32) (t : ℝ) (i j : blockIx 2 h) : blockMat h (sand D t) i j = 3 * (term D 0 0 i j + Real.sqrt 3*t*term D 0 1 i j + Real.sqrt 3*t*term D 1 0 i j + (Real.sqrt 3*t)^2*term D 1 1 i j) := (blockSand D t h i j).trans (congrArg (fun x : ℝ => 3*x) (diagExp D t (formUnit j.val) i.val))
private theorem pentry (h : Fin 32) (t : ℝ) (i j : blockIx 2 h) : blockMat h (pencil 1 t) i j = 3 * (term comp3 0 0 i j + Real.sqrt 3*t*term comp3 0 1 i j + Real.sqrt 3*t*term comp3 1 0 i j + (Real.sqrt 3*t)^2*term comp3 1 1 i j) := (congrArg (fun A => blockMat h A i j) (pencilSand t)).trans (pentryG comp3 h t i j)
private def sZ (h : Fin 32) (l m : Fin 2) (i j : blockIx 2 h) := slice h.val (axis l) (axis m) (code i.val) (code j.val)
private theorem se (h : Fin 32) (l m : Fin 2) (i j : blockIx 2 h) : pairScale i.val * term comp3 l m i j * scale (axis l) = (sZ h l m i j : ℝ) * pairScale j.val * scale (axis m) := slice_entry h l m i j
private theorem arith (x y r t a b c d A B C D : ℝ) (hr : r*r=3) (hp : r≠0) (e0 : x*a=A*y) (e1 : x*b=B*y*r) (e2 : x*c*r=C*y) (e3 : x*d*r=D*y*r) : x*(3*(a+r*t*b+r*t*c+(r*t)^2*d)) = (3*A+t*(9*B+3*C)+t*t*(9*D))*y := by
  have ed : x*d=D*y := mul_right_cancel₀ hp e3
  linear_combination 3*e0 + 3*r*t*e1 + 3*t*e2 + 3*r^2*t^2*ed + (3*t*B*y+3*t^2*D*y)*hr
private theorem sc (h : Fin 32) (k : Fin 7) (i j : blockIx 2 h) : sampleMat h k i j = 3*sZ h 0 0 i j + (k.val:ℤ)*(9*sZ h 0 1 i j + 3*sZ h 1 0 i j) + (k.val:ℤ)*k.val*(9*sZ h 1 1 i j) := rfl
attribute [local irreducible] term sZ sampleMat pencil
theorem sample_entry (h : Fin 32) (k : Fin 7) (i j : blockIx 2 h) : pairScale i.val * blockMat h (pencil 1 (k.val : ℝ)) i j = (sampleMat h k i j : ℝ) * pairScale j.val := by
  rw [pentry,sc]; push_cast
  have s0 : scale (axis 0) = 1 := rfl
  have s1 : scale (axis 1) = Real.sqrt 3 := rfl
  apply arith _ _ _ _ _ _ _ _ _ _ _ _ (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]) (by positivity)
  · simpa only [s0,mul_one] using se h 0 0 i j
  · simpa only [s0,s1,mul_one] using se h 0 1 i j
  · simpa only [s0,s1,mul_one] using se h 1 0 i j
  · simpa only [s1] using se h 1 1 i j
end F4InstantonComplex.FrameCert.Diag
