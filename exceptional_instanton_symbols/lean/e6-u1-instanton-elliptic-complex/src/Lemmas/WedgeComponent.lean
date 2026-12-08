import Lemmas.WedgeAxisSigned
import Lemmas.WedgeGramTransfer
namespace E6InstantonComplex
noncomputable section
open AxisCAR
private def oneIso : Fin 54 ≃ IncTuple 1 where
  toFun := s1
  invFun t := t.1 0
  left_inv _ := rfl
  right_inv _ := (tuple1_eq.mpr rfl).symm
private def pairIso : {p : Fin 54 × Fin 54 // p.1 < p.2} ≃ IncTuple 2 where
  toFun p := s2 p.1.1 p.1.2 p.2
  invFun t := ⟨(t.1 0,t.1 1),t.2 (by decide : (0:Fin 2) < 1)⟩
  left_inv _ := rfl
  right_inv _ := (tuple2_eq.mpr ⟨rfl,rfl⟩).symm
private lemma triangle (f : IncTuple 2 → ℝ) : (∑ i : Fin 54, ∑ j : Fin 54, if h : i < j then f (s2 i j h) else 0) = ∑ t, f t := by
  classical
  let g (p : Fin 54 × Fin 54) := if h : p.1 < p.2 then f (s2 p.1 p.2 h) else 0
  let s := Finset.univ.filter (fun p : Fin 54 × Fin 54 => p.1 < p.2)
  calc _ = ∑ p, g p := (Fintype.sum_prod_type g).symm
       _ = ∑ p ∈ s, g p := by apply (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm; intro x hx hn; simp at hn; simp [g,hn]
       _ = ∑ p : {p : Fin 54 × Fin 54 // p.1 < p.2}, g p.1 := Finset.sum_subtype s (by simp [s]) g
       _ = ∑ p : {p : Fin 54 × Fin 54 // p.1 < p.2}, f (pairIso p) := by apply Finset.sum_congr rfl; intro p _; change (if h : p.val.1 < p.val.2 then _ else _) = _; rw [dite_eq_left p.property]; rfl
       _ = ∑ t, f t := pairIso.sum_comp f
/-- The factor 2 counts the two entries of each increasing pair. -/
theorem wedgeHSNorm (v : Form 2) : ∑ i : Fin 54, ‖(wedge1 (k := 1) (eVec i)).adjoint v‖^2 = 2 * ‖v‖^2 := by
  classical
  let f (i j : Fin 54) := if h : i < j then v (s2 i j h)^2 else 0
  have hn (z : Form 1) : ‖z‖^2 = ∑ j, (z (s1 j))^2 := by rw [EuclideanSpace.real_norm_sq_eq,←oneIso.sum_comp (fun t => z t ^ 2)]; rfl
  have he (i j) : (((wedge1 (eVec i)).adjoint v : Form 1) (s1 j))^2 = f i j + f j i := by
    rw [del1]; by_cases h : i < j
    · simp [f,h,not_lt_of_ge h.le]
    · by_cases h' : j < i <;> simp [f,h,h']
  simp_rw [hn,he,Finset.sum_add_distrib]; rw [Finset.sum_comm (f := fun i j => f j i)]
  have hf : (∑ i, ∑ j, f i j) = ‖v‖^2 := by rw [EuclideanSpace.real_norm_sq_eq]; exact triangle (fun t => v t^2)
  linarith
private theorem splitWedge (k : ℕ) (x : V) (v : Form k) : wedge1 x v = ∑ i : Fin 54, x i • wedge1 (eVec i) v := by
  classical
  ext t; simp [wedge1,eVec,Finset.sum_apply,Finset.mul_sum]; rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _; simp [mul_left_comm,mul_assoc]
private theorem splitAdjoint (k : ℕ) (x : V) (v : Form (k+1)) : (wedge1 x).adjoint v = ∑ i : Fin 54, x i • (wedge1 (eVec i)).adjoint v := by
  apply ext_inner_right ℝ; intro w; rw [LinearMap.adjoint_inner_left,splitWedge k x w,inner_sum,sum_inner]; apply Finset.sum_congr rfl; intro i _; rw [real_inner_smul_left,real_inner_smul_right,LinearMap.adjoint_inner_left]
theorem wedgeMixedCAR (x : V) (v : Form 2) (i : Fin 54) : (wedge1 (eVec i)).adjoint (wedge1 x v) + wedge1 x ((wedge1 (k := 1) (eVec i)).adjoint v) = x i • v := by
  rw [splitWedge 2 x v,splitWedge 1 x ((wedge1 (eVec i)).adjoint v),map_sum]
  simp_rw [map_smul]; rw [← Finset.sum_add_distrib]
  calc _ = ∑ j : Fin 54, if i = j then x i • v else 0 := by
         apply Finset.sum_congr rfl; intro j _; rw [← smul_add]
         have hh := LinearMap.congr_fun (wedgeAxisCAR i j) v
         simp only [LinearMap.add_apply,LinearMap.comp_apply] at hh
         rw [hh]; by_cases hij : i = j <;> simp [hij]
       _ = _ := by simp
theorem wedgeTwo_norm_identity (x : V) (v : Form 2) : ‖wedge1 x v‖^2 + ‖(wedge1 (k := 1) x).adjoint v‖^2 = ‖x‖^2 * ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq (wedge1 x v),← real_inner_self_eq_norm_sq ((wedge1 (k := 1) x).adjoint v)]
  conv_lhs => lhs; lhs; rw [splitWedge]
  conv_lhs => rhs; lhs; rw [splitAdjoint]
  rw [sum_inner,sum_inner,EuclideanSpace.real_norm_sq_eq x,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _
  rw [real_inner_smul_left,real_inner_smul_left,← (wedge1 (eVec i)).adjoint_inner_right v (wedge1 x v),(wedge1 x).adjoint_inner_right ((wedge1 (eVec i)).adjoint v) v,real_inner_comm v (wedge1 x ((wedge1 (eVec i)).adjoint v))]
  have he := congrArg (fun w : Form 2 => inner ℝ v w) (wedgeMixedCAR x v i)
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at he
  rw [← mul_add,he]; ring
theorem wedgeComponent (x : V) (v : Q2) (i : Fin 54) : (wedgeGramSlice i).adjoint (W3.orthogonalProjectionOnto (wedge1 x (v : Form 2))) = -e6u1Subspace.orthogonalProjectionOnto (wedge1 x ((wedge1 (k := 1) (eVec i)).adjoint (v : Form 2))) := by
  have he : (wedgeGramSlice i).adjoint (W3.orthogonalProjectionOnto (wedge1 x (v : Form 2))) = e6u1Subspace.orthogonalProjectionOnto ((wedge1 (eVec i)).adjoint (wedge1 x (v : Form 2))) := by
    apply ext_inner_right ℝ; intro g
    rw [LinearMap.adjoint_inner_left,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,LinearMap.adjoint_inner_left]; rfl
  have hh := congrArg (fun z => e6u1Subspace.orthogonalProjectionOnto z) (wedgeMixedCAR x v i)
  rw [map_add,map_smul,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal v.property,smul_zero] at hh
  exact he.trans (eq_neg_of_add_eq_zero_left hh)
end
end E6InstantonComplex
