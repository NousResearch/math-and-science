import Lemmas.Split
namespace E6Sp4InstantonComplex
namespace TwoSparse
abbrev RP := Fin 42 × Fin 42
private def mkPair (p : RP) (h : p.1 < p.2) : IncTuple 2 := ⟨![p.1,p.2],Fin.strictMono_iff_lt_succ.mpr (by intro a; fin_cases a; exact h)⟩
private def good (p : RP) := p.1 < p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
private instance (p : RP) : Decidable (good p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
private noncomputable def pairEval : CF 2 →ₗ[ℂ] (RP → ℂ) := LinearMap.pi fun p => if h : good p then LinearMap.proj (mkPair p h.1) else 0
private def v (j : Fin 36) (p : RP) : ℤ := if good p then splitEntry j p.1 p.2 else 0
private theorem eval_spec (g : Fin 36) (p : RP) : pairEval (erase (splitForm g)) p = (v g p : ℂ) := by
  by_cases h : good p
  · have hh : ¬∃ j, (mkPair p h.1).val j = 0 := by rintro ⟨j,hj⟩; fin_cases j; exact h.2.1 hj; exact h.2.2 hj
    simp only [pairEval,v,LinearMap.pi_apply,dite_eq_left h,ite_eq_left h,LinearMap.proj_apply,LinearMap.coe_mk,AddHom.coe_mk,erase,ite_eq_right hh,splitForm]; rfl
  · simp [pairEval,v,h]
private noncomputable def dualMap : List (RP × ℤ) → (RP → ℂ) →ₗ[ℂ] ℂ
| [] => 0
| (x,b) :: l => (b : ℂ) • LinearMap.proj x + dualMap l
private theorem dualMap_int (l : List (RP × ℤ)) (u : RP → ℤ) : dualMap l (fun x => (u x : ℂ)) = ((l.map (fun p => p.2 * u p.1)).sum : ℤ) := by
  induction l with
  | nil => simp [dualMap]
  | cons p l ih => rcases p with ⟨x,b⟩; simp [dualMap,ih,smul_eq_mul]
private def w (g : Fin 36) : List (RP × ℤ) := match g.val with
| 1 => [((3,12),1),((4,11),-1)]
| 16 => [((1,14),-1),((2,13),-1),((3,12),-1),((4,11),1)]
| 27 => [((1,14),-1),((3,12),-1)]
| 34 => [((2,13),-1),((3,12),-1)]
| n => [([((1,6),-1),((0,0),0),((1,38),1),((4,39),-1),((1,34),-1),((2,35),1),((2,30),1),((1,31),-1),((8,15),1),((8,39),-1),((12,39),-1),((8,35),1),((10,35),1),((8,31),-1),((9,31),-1),((1,10),-1),((0,0),0),((1,26),1),((2,27),-1),((2,22),-1),((1,23),1),((4,15),1),((4,27),-1),((6,27),-1),((4,23),1),((5,23),1),((1,12),-1),((0,0),0),((4,18),1),((1,19),-1),((2,15),1),((2,19),-1),((3,19),-1),((2,12),-1),((0,0),0),((1,15),1)] : List (RP × ℤ)).getD n ((0,0),0)]
private def d (g : Fin 36) : ℤ := if [0,8,15,21,26,30,33,35].contains g.val then 1 else 2
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert : ∀ i j, ((w i).map (fun p => p.2 * v j p.1)).sum = if j=i then d i else 0 := by intro i; fin_cases i <;> decide +kernel
theorem erasedLI : LinearIndependent ℂ (fun g => erase (splitForm g)) := by
  apply LinearIndependent.of_comp pairEval
  have he : pairEval ∘ (fun g => erase (splitForm g)) = fun g p => (v g p : ℂ) := funext fun _ => funext (eval_spec _)
  rw [he,Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (dualMap (w i)) hc
  simp only [map_sum,map_smul,map_zero,dualMap_int] at h
  simp only [cert,apply_ite (fun x : ℤ => (x : ℂ)),Int.cast_zero,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  have hd : ∀ i, d i ≠ 0 := by decide +kernel
  exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast hd i)
end TwoSparse
theorem two_ranks : Module.finrank ℂ C2a = 36 ∧ Module.finrank ℂ (C2a.map erase) = 36 := by
  have h : LinearIndependent ℂ splitForm := LinearIndependent.of_comp erase TwoSparse.erasedLI
  refine ⟨finrank_span_eq_card h,?_⟩
  rw [C2a,Submodule.map_span,← Set.range_comp']; exact finrank_span_eq_card TwoSparse.erasedLI
end E6Sp4InstantonComplex
