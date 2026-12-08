import Lemmas.Frozen
namespace E6InstantonComplex
noncomputable section

def derivBlock := Submodule.span ℝ {w : Form 2 | ∃ A B, w = f4DerivForm A B}
def jordanBlock := Submodule.span ℝ {w : Form 2 | ∃ A, jtrace A = 0 ∧ w = iJordanForm A}
def albertZero : Albert := ⟨0,0,0,0,0,0⟩
lemma jinner_zero_right (X : Albert) : jinner X albertZero = 0 := by simp [jinner, jtrace, jmul, odot, albertZero]
lemma jinner_zero_left (X : Albert) : jinner albertZero X = 0 := by simp [jinner, jtrace, jmul, odot, albertZero]
lemma jmul_zero (A : Albert) : jmul A albertZero = albertZero := by cases A; simp [jmul, albertZero, odot, oconj, omul]; rfl
lemma jderiv_zero (A B : Albert) : jderiv A B albertZero = albertZero := by simp only [jderiv, jmul_zero]; simp [Albert.sub, albertZero]; rfl
lemma toAlbert27_zero : toAlbert27 0 = albertZero := by simp [toAlbert27, albertZero]; rfl
lemma re_zero (i : Fin 54) (hi : 27 ≤ i.val) : reAlbert (eVec i) = albertZero := by
  have h (j : Fin 27) : eVec i ⟨j.val, by omega⟩ = 0 := by
    have H : (⟨j.val, by omega⟩ : Fin 54) ≠ i := by intro e; have := congrArg Fin.val e; dsimp at this; omega
    simp [eVec, H]
  unfold reAlbert
  rw [show (fun j : Fin 27 => eVec i ⟨j.val, by omega⟩) = 0 from funext h, toAlbert27_zero]
lemma im_zero (i : Fin 54) (hi : i.val < 27) : imAlbert (eVec i) = albertZero := by
  have h (j : Fin 27) : eVec i ⟨27 + j.val, by omega⟩ = 0 := by
    have H : (⟨27 + j.val, by omega⟩ : Fin 54) ≠ i := by intro e; have := congrArg Fin.val e; dsimp at this; omega
    simp [eVec, H]
  unfold imAlbert
  rw [show (fun j : Fin 27 => eVec i ⟨27+j.val, by omega⟩) = 0 from funext h, toAlbert27_zero]
def realIdx (i : Fin 27) : Fin 54 := ⟨i.val, by omega⟩
def imagIdx (i : Fin 27) : Fin 54 := ⟨27 + i.val, by omega⟩
def mixedPair (i j : Fin 27) : IncTuple 2 := ⟨![realIdx i, imagIdx j], by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro k; fin_cases k; change i.val < 27 + j.val; omega⟩
def basisA (i : Fin 27) : Albert := toAlbert27 (Pi.single i 1)
lemma re_realIdx (i : Fin 27) : reAlbert (eVec (realIdx i)) = basisA i := by
  unfold reAlbert basisA
  congr 1; funext j
  change (Pi.single (M := fun _ : Fin 54 => ℝ) (realIdx i) 1) (realIdx j) = Pi.single (M := fun _ : Fin 27 => ℝ) i 1 j
  by_cases h : j = i
  · subst j; simp
  · have H : realIdx j ≠ realIdx i := fun e => h (Fin.ext (congrArg (fun x : Fin 54 => x.val) e))
    simp [h,H]
lemma im_imagIdx (i : Fin 27) : imAlbert (eVec (imagIdx i)) = basisA i := by
  unfold imAlbert basisA
  congr 1; funext j
  change (Pi.single (M := fun _ : Fin 54 => ℝ) (imagIdx i) 1) (imagIdx j) = Pi.single (M := fun _ : Fin 27 => ℝ) i 1 j
  by_cases h : j = i
  · subst j; simp
  · have H : imagIdx j ≠ imagIdx i := by intro e; apply h; apply Fin.ext; have := congrArg Fin.val e; dsimp [imagIdx] at this; omega
    simp [h,H]
lemma iJordan_mixed (A : Albert) (i j : Fin 27) : iJordanForm A (mixedPair i j) = jinner (jmul A (basisA i)) (basisA j) := by
  change jinner (jmul A (reAlbert (eVec (realIdx i)))) (imAlbert (eVec (imagIdx j))) - jinner (jmul A (imAlbert (eVec (realIdx i)))) (reAlbert (eVec (imagIdx j))) = _
  rw [re_realIdx, im_imagIdx, im_zero _ (show i.val < 27 from i.isLt), jmul_zero, jinner_zero_left, sub_zero]
private def mixed (t : IncTuple 2) : Prop := (t.1 0).val < 27 ∧ 27 ≤ (t.1 1).val
private def vanishing (P : IncTuple 2 → Prop) : Submodule ℝ (Form 2) where
  carrier := {w | ∀ t, P t → w t = 0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb t ht; simp [ha t ht, hb t ht]
  smul_mem' := by intro a b hb t ht; simp [hb t ht]
private theorem deriv_vanishes : derivBlock ≤ vanishing mixed := by
  apply Submodule.span_le.mpr
  rintro w ⟨A,B,rfl⟩ t ⟨hl,hr⟩
  change jinner (jderiv A B (reAlbert (eVec (t.1 0)))) (reAlbert (eVec (t.1 1))) + jinner (jderiv A B (imAlbert (eVec (t.1 0)))) (imAlbert (eVec (t.1 1))) = 0
  simp [im_zero _ hl, re_zero _ hr, jderiv_zero, jinner_zero_left, jinner_zero_right]
private theorem jordan_vanishes : jordanBlock ≤ vanishing (fun t => ¬mixed t) := by
  apply Submodule.span_le.mpr
  rintro w ⟨A,_,rfl⟩ t h
  have hlt : (t.1 0).val < (t.1 1).val := t.2 (show (0:Fin 2) < 1 by decide)
  change jinner (jmul A (reAlbert (eVec (t.1 0)))) (imAlbert (eVec (t.1 1))) - jinner (jmul A (imAlbert (eVec (t.1 0)))) (reAlbert (eVec (t.1 1))) = 0
  unfold mixed at h
  by_cases h0 : (t.1 0).val < 27
  · have h1 : (t.1 1).val < 27 := by omega
    simp [im_zero _ h0, im_zero _ h1, jmul_zero, jinner_zero_left, jinner_zero_right]
  · have h1 : 27 ≤ (t.1 1).val := by omega
    simp [re_zero _ (Nat.le_of_not_gt h0), re_zero _ h1, jmul_zero, jinner_zero_left, jinner_zero_right]

theorem reducedRankSplit : Module.finrank ℝ e6Subspace = Module.finrank ℝ derivBlock + Module.finrank ℝ jordanBlock := by
  have hd : Disjoint derivBlock jordanBlock := by
    rw [Submodule.disjoint_def]
    intro w hw hj
    ext t
    by_cases h : mixed t
    · exact deriv_vanishes hw t h
    · exact jordan_vanishes hj t h
  have hs : e6Subspace = derivBlock ⊔ jordanBlock := Submodule.span_union _ _
  have he := Submodule.finrank_sup_add_finrank_inf_eq derivBlock jordanBlock
  rw [hd.eq_bot] at he
  rw [hs]; simpa using he
end
end E6InstantonComplex
