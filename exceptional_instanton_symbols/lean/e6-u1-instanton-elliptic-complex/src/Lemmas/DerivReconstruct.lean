import Lemmas.DerivSparseWitness
namespace E6InstantonComplex
open DSp
private noncomputable def opl : List (Fin 52 × ℤ) → Module.End ℝ AC
 | [] => 0
 | z::l => (z.2:ℝ) • rawDOper (derivPick z.1) + opl l
private lemma eval_comb (l : List (Fin 52 × ℤ)) (g : O) (s : J) (h : ∀ z ∈ l, pairGrade (derivPick z.1) = g) : liftV (g ^^^ grade s) (comb l s) = (4:ℝ) • opl l (rawDUnit s) := by
  induction l with
  | nil => simp [comb,opl,lift_zero]
  | cons z l ih =>
    have hz := h z (List.mem_cons_self ..)
    have hl := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [comb,List.map_cons,List.sum_cons,lift_add,lift_smul] at *
    rw [←hz,scol_eval,hz,hl]
    simp only [opl,LinearMap.add_apply,LinearMap.smul_apply,smul_add]; rw [smul_comm]
private lemma good_op (p : DPair) (h : good p) : (4:ℝ) • rawDOper p = opl (weights p) := by
  apply dOper_ext; intro r s
  apply congrArg (dReadL r)
  apply smul_right_injective AC (show (4:ℝ) ≠ 0 by norm_num)
  have he := congrArg (liftV (pairGrade p ^^^ grade s)) (h.2 s)
  rw [lift_smul,scol_eval,eval_comb _ _ _ h.1] at he
  exact he
private noncomputable def projD : Module.End ℝ (Form 2) := ∑ i, (derivPivot i).smulRight ((derivDiag i)⁻¹ • derivGen (derivPick i))
private lemma projD_apply (x : Form 2) : projD x = ∑ i, ((derivPivot i x) / derivDiag i) • derivGen (derivPick i) := by simp only [projD,LinearMap.sum_apply,LinearMap.smulRight_apply,smul_smul,div_eq_mul_inv]
private lemma projD_pick (j : Fin 52) : derivGen (derivPick j) ∈ projD.eqLocus LinearMap.id := by
  change projD _ = _
  rw [projD_apply]; simp only [derivMinor]
  rw [Finset.sum_eq_single j]
  · simp [show derivDiag j ≠ 0 by unfold derivDiag; split <;> norm_num]
  · intro b _ hb; simp [hb]
  · simp
private lemma fixed_raw (i : Fin 52) : dOperForm (rawDOper (derivPick i)) ∈ projD.eqLocus LinearMap.id := by
  apply ((projD.eqLocus LinearMap.id).smul_mem_iff (dPairScale_ne (derivPick i))).mp
  rw [←derivGen_from_oper]; exact projD_pick i
private lemma fixed_opl (l : List (Fin 52 × ℤ)) : dOperForm (opl l) ∈ projD.eqLocus LinearMap.id := by
  induction l with
  | nil => simp [opl]
  | cons z l ih =>
    rw [opl,map_add,map_smul]; apply (projD.eqLocus LinearMap.id).add_mem _ ih
    change projD ((z.2:ℝ) • dOperForm (rawDOper (derivPick z.1))) = (z.2:ℝ) • dOperForm (rawDOper (derivPick z.1))
    rw [map_smul]; exact congrArg (fun v : Form 2 => (z.2 : ℝ) • v) (show projD _ = _ from fixed_raw z.1)
private lemma fixed_good (p : DPair) (h : good p) : derivGen p ∈ projD.eqLocus LinearMap.id := by
  rw [derivGen_from_oper]; apply (projD.eqLocus LinearMap.id).smul_mem
  apply ((projD.eqLocus LinearMap.id).smul_mem_iff (show (4:ℝ) ≠ 0 by norm_num)).mp
  rw [←map_smul,good_op p h]; exact fixed_opl _
theorem derivReconstruct (j : DPair) : derivGen j = ∑ i, (derivPivot i (derivGen j) / derivDiag i) • derivGen (derivPick i) := by
  rw [←projD_apply]; symm
  change derivGen j ∈ projD.eqLocus LinearMap.id
  rcases j with ⟨a,b⟩
  rcases lt_trichotomy a b with h | h | h
  · exact fixed_good _ (coeffCert a b h)
  · subst b; rw [derivGen_from_oper]; simp [rawDOper,dOper]
  · have hs : derivGen (a,b) = -derivGen (b,a) := derivForm_swap _ _
    rw [hs]; exact (projD.eqLocus LinearMap.id).neg_mem (fixed_good _ (coeffCert b a h))
end E6InstantonComplex
