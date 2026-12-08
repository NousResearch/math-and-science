import Lemmas.SplitDefs
namespace E7Spin12Sp1InstantonComplex
namespace TwoRank
abbrev RP := Fin 64 × Fin 64
private def mkPair (p : RP) (h : p.1 < p.2) : IncTuple 2 := ⟨![p.1,p.2],Fin.strictMono_iff_lt_succ.mpr (by intro a; fin_cases a; exact h)⟩
private def good (p : RP) := p.1 < p.2 ∧ p.1 ≠ 0 ∧ p.2 ≠ 0
private instance (p : RP) : Decidable (good p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))
private noncomputable def pairEval : CF 2 →ₗ[ℂ] (RP → ℂ) := LinearMap.pi fun p => if h : good p then LinearMap.proj (mkPair p h.1) else 0
private def v (j : Fin 69) (p : RP) : ℤ := if good p then splitEntry j p.1 p.2 else 0
private theorem eval_spec (g : Fin 69) (p : RP) : pairEval (erase 0 (splitForm g)) p = (v g p : ℂ) := by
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
private def diag (a b c d e f g : ℤ) : List (RP × ℤ) := [((1,62),a),((2,61),b),((3,60),c),((4,59),d),((6,57),e),((8,55),f),((16,47),g)]
private def w (g : Fin 69) : List (RP × ℤ) := match g.val with
| 0 => diag 1 0 1 1 1 0 0
| 1 => diag 1 0 1 (-1) (-1) 0 0
| 2 => diag 1 2 1 1 (-1) 0 0
| 3 => diag 1 2 1 (-1) (-1) (-2) 0
| 4 => diag 1 2 1 (-1) (-1) 0 2
| 5 => diag (-1) (-4) (-3) 1 3 2 (-2)
| 66 => diag 0 1 1 0 0 0 0
| 67 => [((1,63),-1)]
| 68 => [((2,60),-1)]
| n => [([((2,63),-1),((4,57),1),((6,59),1),((1,60),1),((4,63),-1),((2,57),-1),((6,61),1),((1,58),-1),((8,63),-1),((2,53),1),((10,61),1),((1,54),1),((16,63),-1),((2,45),-1),((18,61),1),((1,46),-1),((32,63),-1),((2,29),1),((34,61),1),((1,30),1),((6,63),-1),((2,59),-1),((4,61),-1),((1,56),1),((10,63),-1),((2,55),1),((8,61),-1),((1,52),-1),((18,63),-1),((2,47),-1),((16,61),-1),((1,44),1),((34,63),-1),((2,31),1),((32,61),-1),((1,28),-1),((12,63),-1),((4,55),1),((8,59),1),((1,50),1),((20,63),-1),((4,47),-1),((16,59),1),((1,42),-1),((36,63),-1),((4,31),1),((32,59),1),((1,26),1),((24,63),-1),((8,47),-1),((16,55),-1),((1,38),1),((40,63),-1),((8,31),1),((32,55),-1),((1,22),-1),((48,63),-1),((16,31),1),((32,47),1),((1,14),1)] : List (RP × ℤ)).getD (n-6) ((0,0),0)]
private def d (g : Fin 69) : ℤ := if g.val < 6 then 4 else if g.val=66 then 2 else 1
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
theorem split_two : Module.finrank ℂ C2s = 66 ∧ Module.finrank ℂ C2a = 69 ∧ Module.finrank ℂ (C2a.map (erase 0)) = 69 := by
  have h : LinearIndependent ℂ splitForm := LinearIndependent.of_comp (erase 0) TwoRank.erasedLI
  refine ⟨finrank_span_eq_card (h.comp (fun g : Fin 66 => (⟨g.val,by omega⟩ : Fin 69)) (fun _ _ h => Fin.ext (congrArg (fun z : Fin 69 => z.val) h))),finrank_span_eq_card h,?_⟩
  rw [C2a,Submodule.map_span,← Set.range_comp']; exact finrank_span_eq_card TwoRank.erasedLI
end E7Spin12Sp1InstantonComplex
