import Lemmas.DiagonalSampleModel
namespace F4InstantonComplex.FrameCert.Diag
private theorem pairEq (p q : IncTuple 2) : p=q ↔ p.val 0=q.val 0 ∧ p.val 1=q.val 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨a,b⟩; apply Subtype.ext; funext i; fin_cases i <;> assumption
private theorem indicator (a b c d e : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] [Decidable e] : ((if a then if c ∧ d then (1:ℝ) else 0 else 0) + if b then if e ∧ d then -1 else 0 else 0) = (if a ∧ c ∧ d then 1 else 0) - if e ∧ b ∧ d then 1 else 0 := by by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases he : e <;> norm_num [ha,hb,hc,hd,he]
private theorem wedgeCoord (l : Fin 2) (p : IncTuple 2) (u : IncTuple 3) : unitW l (formUnit p) u = (if code3 u = (axis l,p.val 0,p.val 1) then 1 else 0) - (if code3 u = (p.val 0,axis l,p.val 1) then 1 else 0) := by
  have hx : (axis l).val < 2 := l.isLt
  have ab := u.property (show (0:Fin 3)<1 by decide); have bc := u.property (show (1:Fin 3)<2 by decide)
  have hz : u.val 2 ≠ axis l := by omega
  rw [unitW,wedge_rc,Fin.sum_univ_three]
  simp only [hz,ite_false,add_zero,formUnit_apply,pairEq]
  simp [cut,Fin.succAbove,code3,Prod.mk.injEq]; exact indicator _ _ _ _ _
private theorem ceq (u v : IncTuple 3) : code3 u = code3 v ↔ u=v := ⟨fun h => tripleEquiv.injective (Subtype.ext h),fun h => h ▸ rfl⟩
private theorem zdeg (l : Fin 2) : deg (axis l) = 0 := by fin_cases l <;> rfl
private theorem invalid (u : IncTuple 3) (a b c : Fin 26) (h : ¬ (a<b ∧ b<c)) : code3 u ≠ (a,b,c) := fun e => h (by have hu := (tripleEquiv u).property; change tripleOK (code3 u) at hu; rwa [e] at hu)
private theorem firstcol (l : Fin 2) (p : IncTuple 2) (h : axis l < p.val 0) : ∃ u : IncTuple 3, code3 u = (axis l,p.val 0,p.val 1) ∧ grade u = grade p ∧ tripleScale u = scale (axis l) * pairScale p ∧ unitW l (formUnit p) = (1:ℝ) • formUnit u := by
  have hp := p.property (show (0:Fin 2)<1 by decide)
  let u := tripleEquiv.symm ⟨(axis l,p.val 0,p.val 1),h,hp⟩
  have eu : code3 u = (axis l,p.val 0,p.val 1) := rfl
  refine ⟨u,eu,?_,?_,?_⟩
  · rw [← grade_code3,eu,← code_grade]; simp [triGrade,ijGrade,code,zdeg]
  · change scale (axis l) * scale (p.val 0) * scale (p.val 1) = scale (axis l) * (scale (p.val 0) * scale (p.val 1)); ring
  · ext v; rw [wedgeCoord]; simp only [invalid v (p.val 0) (axis l) (p.val 1) (by omega),ite_false,sub_zero,← eu,ceq,one_smul,formUnit_apply]
private theorem secondcol (l : Fin 2) (p : IncTuple 2) (h : p.val 0 < axis l) (h' : axis l < p.val 1) : ∃ u : IncTuple 3, code3 u = (p.val 0,axis l,p.val 1) ∧ grade u = grade p ∧ tripleScale u = scale (axis l) * pairScale p ∧ unitW l (formUnit p) = (-1:ℝ) • formUnit u := by
  let u := tripleEquiv.symm ⟨(p.val 0,axis l,p.val 1),h,h'⟩
  have eu : code3 u = (p.val 0,axis l,p.val 1) := rfl
  refine ⟨u,eu,?_,?_,?_⟩
  · rw [← grade_code3,eu,← code_grade]; simp [triGrade,ijGrade,code,zdeg]
  · change scale (p.val 0) * scale (axis l) * scale (p.val 1) = scale (axis l) * (scale (p.val 0) * scale (p.val 1)); ring
  · ext v; rw [wedgeCoord]; simp only [invalid v (axis l) (p.val 0) (p.val 1) (by omega),ite_false,zero_sub,←eu,ceq,neg_one_smul,PiLp.neg_apply,formUnit_apply]
theorem wedge_push (l : Fin 2) (p : IncTuple 2) : columnShape l p := by
  have hp := p.property (show (0:Fin 2)<1 by decide); have hl : (axis l).val < 2 := l.isLt
  unfold columnShape push; dsimp only [code]
  by_cases e : axis l = p.val 0 ∨ axis l = p.val 1
  · simp only [e,ite_true]; ext u; rw [wedgeCoord]; simp [invalid u (axis l) (p.val 0) (p.val 1) (by omega),invalid u (p.val 0) (axis l) (p.val 1) (by omega)]
  · simp only [e,ite_false]; by_cases b : axis l < p.val 0
    · simpa [b] using firstcol l p b
    · simpa [b] using secondcol l p (by omega) (by omega)
end F4InstantonComplex.FrameCert.Diag
