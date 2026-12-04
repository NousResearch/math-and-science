import Lemmas.RotationColumnFormula
namespace F4InstantonComplex.RotCert
open FrameCert
open scoped Classical
private noncomputable abbrev X (n : ℕ) := ac (raw n)
private abbrev ui (i : Fin 26) := i.val+1
private abbrev pv (i : Fin 26) := cyc (sl (ui i))
private abbrev rv (i : Fin 26) := cyc (pv i)
private lemma proj_e (a j : Fin 26) : coordV a (eVec j) = if j=a then 1 else 0 := by
  change (Pi.single (M := fun _ : Fin 26 => ℝ) j 1) a = _
  simp [Pi.single_apply,eq_comm]
private lemma diff_e (i j : Fin 26) (hj : 2 ≤ j.val) : diffCoeff i (eVec j) = 0 := by
  have h0 : j ≠ 0 := by omega
  have h1 : j ≠ 1 := by omega
  unfold diffCoeff; split_ifs <;> simp only [add_apply,sub_apply,smul_apply,proj_e,h0,h1,↓reduceIte,smul_zero,add_zero,sub_zero]
private lemma piece_diag (i : Fin 26) (z : ℝ) (n : Fin 3) : piece i z (X n).2 = 0 := by
  classical
  apply Finset.sum_eq_zero; intro j _
  split_ifs with h
  · rw [dcoord n j h.1,zero_smul]
  · rfl
private lemma piece_e (i j : Fin 26) (z : ℝ) : piece i z (eVec j) = if mixedSlot i j then ((1-z^2)/(1+z^2)-1) • eVec j + (2*z/(1+z^2)) • mixedColumn i j else 0 := by
  classical
  unfold piece
  rw [Finset.sum_eq_single j]
  · simp only [proj_e,ite_true,one_smul]
  · intro l _ hl; simp only [proj_e,Ne.symm hl,↓reduceIte,zero_smul,ite_self]
  · simp
private lemma scaled (i : Fin 26) (hi : 2 ≤ i.val) (z : ℝ) (p : AC) : (1+z*z)^2 • Lft (rotationOperator i z) p = (1+z*z)^2 • p + (-8*z^2) • (diffCoeff i p.2 • (X (pv i) - X (rv i)) + coordV i p.2 • X (ui i)) + (2*z*(1-z^2)) • (diffCoeff i p.2 • ((-2:ℝ) • X (ui i)) + coordV i p.2 • ((2:ℝ) • (X (pv i) - X (rv i)))) + (1+z*z)^2 • emb (piece i z p.2) := by
  have hd : denR z ≠ 0 := by dsimp [denR]; positivity
  have hx : emb (eVec i) = X (ui i) := (raw_slot i hi).symm
  have hy : emb (diffV i) = X (pv i) - X (rv i) := raw_diff i
  rw [op_apply,show (1+z*z)^2 = denR z by simp [denR,pow_two],smul_add,smul_add,smul_add]
  simp only [smul_smul,mul_div_cancel₀ _ hd]
  simp only [map_add,map_smul,hx,hy]
private lemma diag_col (i : Fin 26) (hi : 2 ≤ i.val) (z : ℤ) (n : Fin 3) : ev (rot (ui i) z n) = (1+(z:ℝ)*z)^2 • Lft (rotationOperator i z) (X n) := by
  rw [scaled i hi, dcoord n i hi, piece_diag, dcoeff]
  have hn : n.val ≠ ui i := by dsimp [ui]; omega
  have h3 : ¬ 3 ≤ n.val := by omega
  simp only [rot, hn, h3, false_and, ↓reduceIte, zero_smul, add_zero, map_zero,smul_zero]
  by_cases hp : n.val = pv i
  · simp only [hp, ↓reduceIte, ev.eq_1, ev.eq_2, add_zero, X]
    push_cast
    module
  · by_cases hr : n.val = rv i
    · have hpr : rv i ≠ pv i := hr ▸ hp
      simp only [hr, hpr, ↓reduceIte, ev.eq_1, ev.eq_2, add_zero, X]
      push_cast
      module
    · simp only [hp, hr, ↓reduceIte, zero_smul,smul_zero,ev.eq_1, ev.eq_2, add_zero, X]
      push_cast
      module
private lemma slot_col (i j : Fin 26) (hi : 2 ≤ i.val) (hj : 2 ≤ j.val) (z : ℤ) : ev (rot (ui i) z (ui j)) = (1+(z:ℝ)*z)^2 • Lft (rotationOperator i z) (X (ui j)) := by
  have h2 : (X (ui j)).2 = eVec j := congrArg Prod.snd (raw_slot j hj)
  have np : ui j ≠ pv i := by dsimp [ui,pv,cyc]; omega
  have nr : ui j ≠ rv i := by dsimp [ui,rv,pv,cyc]; omega
  have h3 : 3 ≤ ui j := by dsimp [ui]; omega
  have hh (l : Fin 26) : sl (ui l) = (l.val-2)/8 := by dsimp [sl,ui]; omega
  have hm' : (3 ≤ ui j ∧ sl (ui j) ≠ sl (ui i)) ↔ mixedSlot i j := by simp [h3,hh,mixedSlot,hj]
  have heq : ui j = ui i ↔ j = i := by simp [ui,Fin.val_inj]
  rw [scaled i hi,h2,diff_e i j hj,piece_e,proj_e]
  simp only [rot,np,nr,↓reduceIte,heq,hm',zero_smul,zero_add]
  by_cases he : j = i
  · subst j
    have hm : ¬ mixedSlot i i := by simp [mixedSlot]
    simp only [hm, ↓reduceIte, one_smul,map_zero,smul_zero,add_zero,ev.eq_2,ev.eq_1,X]
    push_cast
    module
  · simp only [he,↓reduceIte,zero_smul,smul_zero,add_zero]
    by_cases hm : mixedSlot i j
    · have hM := raw_mixed i j hi hm
      change ev (wt (prod (ui i) (ui j)) (if sl (ui j) = pv i then 1 else -1)) = emb (mixedColumn i j) at hM
      rw [ev_wt] at hM
      have hx : emb (eVec j) = X (ui j) := (raw_slot j hj).symm
      simp only [hm,↓reduceIte,ev.eq_2,ev_wt,map_add,map_smul,hx,←hM,X]
      push_cast
      have hd : 1+(z:ℝ)^2 ≠ 0 := by positivity
      match_scalars <;> field_simp [hd] <;> ring
    · simp only [hm,↓reduceIte,ev.eq_2,ev.eq_1,map_zero,smul_zero,add_zero,X]
      push_cast
      module
theorem columns_spec (i : Fin 26) (hi : 2 ≤ i.val) (k : Fin 9) (n : Fin 27) : ev (rot (i.val+1) k n) = ((1+(k.val:ℝ)*k.val)^2) • Lft (rotationOperator i k.val) (b n) := by
  by_cases hn : n.val < 3
  · simpa only [Int.cast_natCast] using diag_col i hi (k.val:ℤ) ⟨n.val,hn⟩
  · let j : Fin 26 := ⟨n.val-1, by omega⟩
    have hj : 2 ≤ j.val := by dsimp [j]; omega
    have hn' : ui j = n.val := by dsimp [j,ui]; omega
    simpa only [Int.cast_natCast,hn'] using slot_col i j hi hj (k.val:ℤ)
end F4InstantonComplex.RotCert
