import Lemmas.SplitDefs
namespace E7Su8InstantonComplex
namespace TwoRank
abbrev RP := Fin 70 × Fin 70
private def mkPair (p : RP) (h : p.1 < p.2) : IncTuple 2 := ⟨![p.1,p.2],Fin.strictMono_iff_lt_succ.mpr (by intro a; fin_cases a; exact h)⟩
private def good (p : RP) := p.1 < p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
private instance (p : RP) : Decidable (good p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
private noncomputable def pairEval : CF 2 →ₗ[ℂ] (RP → ℂ) := LinearMap.pi fun p => if h : good p then LinearMap.proj (mkPair p h.1) else 0
private def v (j : Fin 63) (p : RP) : ℤ := if good p then splitEntry j p.1 p.2 else 0
private theorem eval_spec (g : Fin 63) (p : RP) : pairEval (erase 0 (splitForm g)) p = (v g p : ℂ) := by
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
private def diag (a b c d e f g : ℤ) : List (RP × ℤ) := [((1,36),a),((2,37),b),((3,38),c),((4,39),d),((5,40),e),((9,44),f),((15,50),g)]
private def w (g : Fin 63) : List (RP × ℤ) := match g.val with
| 0 => diag (-10) 4 6 (-6) 2 (-10) 8
| 1 => diag 6 (-4) (-2) 2 (-6) 6 (-8)
| 2 => diag 6 (-4) (-2) 2 2 6 0
| 3 => diag (-2) (-4) (-2) 2 (-6) 6 0
| 4 => diag 6 4 (-2) 2 2 (-2) 0
| 5 => diag (-2) (-4) (-2) 2 2 (-2) 0
| 6 => diag (-2) 4 6 2 2 (-2) 0
| n => [([((50,69),-1),((40,69),-1),((36,69),-1),((35,69),-1),((35,68),-1),((35,67),-1),((35,66),-1),((15,40),-1),((15,36),-1),((15,35),-1),((16,35),-1),((17,35),-1),((18,35),-1),((5,36),1),((5,35),1),((6,35),1),((7,35),1),((8,35),1),((1,35),-1),((2,35),-1),((3,35),-1),((4,35),-1),((2,36),1),((3,36),1),((4,36),1),((3,37),-1),((4,37),-1),((4,38),1),((15,34),-1),((5,34),1),((1,34),-1),((2,30),-1),((1,30),1),((1,29),-1),((1,28),1),((5,50),1),((1,50),-1),((2,54),-1),((1,54),1),((1,55),-1),((1,56),1),((1,40),-1),((2,44),-1),((1,44),1),((1,45),-1),((1,46),1),((6,44),-1),((5,44),1),((5,45),-1),((5,46),1),((1,37),-1),((1,38),1),((1,39),-1),((2,38),1),((2,39),-1),((3,39),-1)] : List (RP × ℤ)).getD (n-7) ((0,0),0)]
private def d (g : Fin 63) : ℤ := if g.val < 7 then 8 else 1
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private theorem cert : ∀ i j, ((w i).map (fun p => p.2 * v j p.1)).sum = if j=i then d i else 0 := by decide +kernel
theorem erasedLI : LinearIndependent ℂ (fun g => erase 0 (splitForm g)) := by
  apply LinearIndependent.of_comp pairEval
  have he : pairEval ∘ (fun g => erase 0 (splitForm g)) = fun g p => (v g p : ℂ) := funext fun _ => funext (eval_spec _)
  rw [he,Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (dualMap (w i)) hc
  simp only [map_sum,map_smul,map_zero,dualMap_int] at h
  simp only [cert,apply_ite (fun x : ℤ => (x : ℂ)),Int.cast_zero,smul_eq_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at h
  have hd : ∀ i, d i ≠ 0 := by decide +kernel
  exact (mul_eq_zero.mp h).resolve_right (by exact_mod_cast hd i)
end TwoRank
theorem split_two : Module.finrank ℂ C2a = 63 ∧ Module.finrank ℂ (C2a.map (erase 0)) = 63 := by
  have h : LinearIndependent ℂ splitForm := LinearIndependent.of_comp (erase 0) TwoRank.erasedLI
  refine ⟨finrank_span_eq_card h,?_⟩
  rw [C2a,Submodule.map_span,← Set.range_comp']; exact finrank_span_eq_card TwoRank.erasedLI
end E7Su8InstantonComplex
