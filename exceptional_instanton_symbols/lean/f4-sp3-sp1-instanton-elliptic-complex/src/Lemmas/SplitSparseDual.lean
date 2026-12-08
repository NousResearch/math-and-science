import Mathlib
namespace F4Sp3Sp1InstantonComplex
private noncomputable def dualMap {A : Type*} : List (A × ℤ) → (A → ℂ) →ₗ[ℂ] ℂ
| [] => 0
| (x,b) :: l => (b : ℂ) • LinearMap.proj x + dualMap l
private theorem dualMap_int {A : Type*} (l : List (A × ℤ)) (v : A → ℤ) : dualMap l (fun x => (v x : ℂ)) = ((l.map (fun p => p.2 * v p.1)).sum : ℤ) := by
  induction l with
  | nil => simp [dualMap]
  | cons p l ih => rcases p with ⟨x,b⟩; simp [dualMap,ih,smul_eq_mul]
theorem sparse_dual_sound {A I : Type*} [Fintype I] [DecidableEq I] (v : I → A → ℤ) (w : I → List (A × ℤ)) (d : I → ℤ) (hd : ∀ i, d i ≠ 0) (h : ∀ i j, ((w i).map (fun p => p.2 * v j p.1)).sum = if j = i then d i else 0) : LinearIndependent ℂ (fun j x => (v j x : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have he := congrArg (dualMap (w i)) hc
  simp only [map_sum,map_smul,map_zero,dualMap_int] at he
  simp only [h, apply_ite (fun x : ℤ => (x : ℂ)),Int.cast_zero,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast hd i)
end F4Sp3Sp1InstantonComplex
