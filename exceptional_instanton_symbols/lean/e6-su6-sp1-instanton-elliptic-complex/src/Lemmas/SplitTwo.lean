import Lemmas.SplitDefs
namespace E6Su6Sp1InstantonComplex
namespace TwoRank
abbrev RP := Fin 40 × Fin 40
private def mkPair (p : RP) (h : p.1 < p.2) : IncTuple 2 := ⟨![p.1,p.2],Fin.strictMono_iff_lt_succ.mpr (by intro a; fin_cases a; exact h)⟩
private def good (p : RP) := p.1 < p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
private instance (p : RP) : Decidable (good p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
private noncomputable def pairEval : CF 2 →ₗ[ℂ] (RP → ℂ) := LinearMap.pi fun p => if h : good p then LinearMap.proj (mkPair p h.1) else 0
private def v (j : Fin 38) (p : RP) : ℤ := if good p then splitEntry j p.1 p.2 else 0
private theorem eval_spec (g : Fin 38) (p : RP) : pairEval (erase 0 (splitForm g)) p = (v g p : ℂ) := by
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
private def diag (a b c d e f : ℤ) : List (RP × ℤ) := [((1,21),a),((2,22),b),((3,23),c),((4,24),d),((7,27),e),((10,30),f)]
private def w (g : Fin 38) : List (RP × ℤ) := match g.val with
| 0 => diag 3 2 (-1) 4 (-3) (-5)
| 1 => diag 3 2 (-1) 1 (-3) (-2)
| 2 => diag 1 2 (-1) 2 (-3) (-1)
| 3 => diag 3 1 (-2) 2 (-3) (-1)
| 4 => diag 3 4 (-5) 2 (-3) (-1)
| 35 => diag (-1) 0 1 0 1 1
| 36 => [((1,18),1)]
| 37 => [((20,39),-1)]
| n => [([((4,30),1),((1,30),-1),((2,33),-1),((1,33),1),((1,34),1),((1,24),1),((2,27),1),((1,27),-1),((1,28),-1),((5,27),1),((4,27),-1),((4,28),-1),((1,22),1),((1,23),1),((2,23),1),((10,24),1),((10,21),-1),((10,20),1),((11,20),1),((12,20),1),((4,21),1),((4,20),-1),((5,20),-1),((6,20),-1),((1,20),1),((2,20),1),((3,20),1),((2,21),1),((3,21),1),((3,22),1)] : List (RP × ℤ)).getD (n-5) ((0,0),0)]
private def d (g : Fin 38) : ℤ := match g.val with | 0 | 4 => 6 | 1 | 3 => 3 | 2 | 35 => 2 | _ => 1
set_option maxHeartbeats 6000000 in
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
theorem split_two : Module.finrank ℂ C2s = 35 ∧ Module.finrank ℂ C2a = 38 := by
  have h : LinearIndependent ℂ splitForm := LinearIndependent.of_comp (erase 0) TwoRank.erasedLI
  constructor
  · exact finrank_span_eq_card (h.comp (fun g : Fin 35 => (⟨g.val,by omega⟩ : Fin 38)) (fun _ _ h => Fin.ext (congrArg (fun z : Fin 38 => z.val) h)))
  · exact finrank_span_eq_card h
end E6Su6Sp1InstantonComplex
