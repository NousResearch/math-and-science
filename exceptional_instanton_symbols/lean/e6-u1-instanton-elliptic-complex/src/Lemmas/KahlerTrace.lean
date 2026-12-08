import Lemmas.Frozen
namespace E6InstantonComplex
noncomputable section
private def diagA (a b c : ℝ) : Albert := ⟨a,b,c,0,0,0⟩
private lemma inner_diag (A : Albert) (a b c : ℝ) : jinner A (diagA a b c) = (A.a*a + A.b*b + A.c*c)/2 := by simp [jinner, jtrace,jmul, diagA, odot]; ring
private lemma prod_zero (A : Albert) : jmul A (diagA 0 0 0) = diagA 0 0 0 := by cases A; simp [jmul, diagA, odot, oconj, omul]; rfl
private lemma deriv_zero (A B : Albert) : jderiv A B (diagA 0 0 0) = diagA 0 0 0 := by simp only [jderiv, prod_zero]; simp [Albert.sub, diagA]; rfl
private lemma eVec_coord (i j : Fin 54) : eVec i j = if j.val = i.val then 1 else 0 := by
  by_cases h : j = i
  · subst j; simp [eVec]
  · simp [eVec, h, show j.val ≠ i.val from fun he => h (Fin.ext he)]
private def diagCol (d : Fin 3) : Albert := diagA (if d.val = 0 then Real.sqrt 2 else 0) (if d.val = 1 then Real.sqrt 2 else 0) (if d.val = 2 then Real.sqrt 2 else 0)
private def rIdx (d : Fin 3) : Fin 54 := ⟨d.val, by omega⟩
private def iIdx (d : Fin 3) : Fin 54 := ⟨27 + d.val, by omega⟩
private lemma basisR (d : Fin 3) : reAlbert (eVec (rIdx d)) = diagCol d := by
  unfold reAlbert toAlbert27 diagCol diagA
  simp only [eVec_coord, rIdx, Albert.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (funext i; simp only [Pi.zero_apply]; split <;> first | omega | rfl) | (split_ifs <;> simp_all)
private lemma basisI (d : Fin 3) : imAlbert (eVec (iIdx d)) = diagCol d := by
  unfold imAlbert toAlbert27 diagCol diagA
  simp only [eVec_coord, iIdx, Albert.mk.injEq, Nat.add_right_inj]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (funext i; simp only [Pi.zero_apply]; split <;> first | omega | rfl) | (split_ifs <;> simp_all)
private lemma basisRI (d : Fin 3) : reAlbert (eVec (iIdx d)) = diagA 0 0 0 := by
  unfold reAlbert toAlbert27 diagA
  simp only [eVec_coord, iIdx, Albert.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (funext i; simp only [Pi.zero_apply]; split <;> first | omega | rfl) | (split <;> first | omega | exact mul_zero _)
private lemma basisIR (d : Fin 3) : imAlbert (eVec (rIdx d)) = diagA 0 0 0 := by
  unfold imAlbert toAlbert27 diagA
  simp only [eVec_coord, rIdx, Albert.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first | (funext i; simp only [Pi.zero_apply]; split <;> first | omega | rfl) | (split <;> first | omega | exact mul_zero _)
private def tracePair (d : Fin 3) : IncTuple 2 := ⟨![rIdx d, iIdx d], by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  fin_cases j
  change d.val < 27 + d.val
  omega⟩
def centerTrace : Form 2 →ₗ[ℝ] ℝ where
  toFun w := w (tracePair 0) + w (tracePair 1) + w (tracePair 2)
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring
private lemma f4_pair (A B : Albert) (d : Fin 3) : f4DerivForm A B (tracePair d) = 0 := by
  change jinner (jderiv A B (reAlbert (eVec (rIdx d)))) (reAlbert (eVec (iIdx d))) + jinner (jderiv A B (imAlbert (eVec (rIdx d)))) (imAlbert (eVec (iIdx d))) = 0
  rw [basisRI, basisIR, basisI, deriv_zero, inner_diag]
  simp only [diagCol, inner_diag]; simp [diagA]
private lemma jordan_pair (A : Albert) (d : Fin 3) : iJordanForm A (tracePair d) = jinner (jmul A (diagCol d)) (diagCol d) := by
  change jinner (jmul A (reAlbert (eVec (rIdx d)))) (imAlbert (eVec (iIdx d))) - jinner (jmul A (imAlbert (eVec (rIdx d)))) (reAlbert (eVec (iIdx d))) = _
  rw [basisR, basisRI, basisIR, basisI, prod_zero, inner_diag]; simp [diagA]
theorem centerTrace_iJordan (A : Albert) : centerTrace (iJordanForm A) = jtrace A := by
  change iJordanForm A (tracePair 0) + iJordanForm A (tracePair 1) + iJordanForm A (tracePair 2) = _
  simp only [jordan_pair, diagCol, inner_diag]
  norm_num [jmul, diagA, odot, jtrace]
  simp [mul_assoc, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)]
theorem centerTrace_f4 (A B : Albert) : centerTrace (f4DerivForm A B) = 0 := by
  change f4DerivForm A B (tracePair 0) + f4DerivForm A B (tracePair 1) + f4DerivForm A B (tracePair 2) = _
  simp [f4_pair]
theorem kahlerNotInE6 : kahlerForm ∉ e6Subspace := by
  have h : e6Subspace ≤ centerTrace.ker := by
    apply Submodule.span_le.mpr
    rintro w (⟨A,B,rfl⟩ | ⟨A,hA,rfl⟩)
    · exact centerTrace_f4 A B
    · exact (centerTrace_iJordan A).trans hA
  intro hk
  have H := h hk
  change centerTrace (iJordanForm albertOne) = 0 at H
  rw [centerTrace_iJordan] at H
  norm_num [albertOne,jtrace] at H

theorem e6u1_finrank_succ : Module.finrank ℝ e6u1Subspace = Module.finrank ℝ e6Subspace + 1 :=
  Submodule.finrank_sup_span_singleton kahlerNotInE6
end
end E6InstantonComplex
