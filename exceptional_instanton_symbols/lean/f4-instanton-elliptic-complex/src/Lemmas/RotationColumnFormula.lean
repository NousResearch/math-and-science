import Lemmas.RotationMixedColumn
namespace F4InstantonComplex.RotCert
open FrameCert
noncomputable abbrev emb : V →ₗ[ℝ] AC := LinearMap.inr ℝ ℝ V
abbrev denR (z : ℝ) := (1+z^2)^2
noncomputable def piece (i : Fin 26) (z : ℝ) (x : V) := by classical exact ∑ j : Fin 26, if mixedSlot i j then (coordV j x) • (((1-z^2)/(1+z^2)-1) • eVec j + (2*z/(1+z^2)) • mixedColumn i j) else 0
lemma op_apply (i : Fin 26) (z : ℝ) (p : AC) : Lft (rotationOperator i z) p = p + (-8*z^2/denR z) • emb (diffCoeff i p.2 • diffV i + coordV i p.2 • eVec i) + (2*z*(1-z^2)/denR z) • emb (diffCoeff i p.2 • ((-2:ℝ) • eVec i) + coordV i p.2 • ((2:ℝ) • diffV i)) + emb (piece i z p.2) := by
  classical
  apply Prod.ext
  · simp [Lft,emb]
  · change rotationOperator i z p.2 = p.2 + _ + _ + piece i z p.2
    simp only [rotationOperator,add_apply,smul_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,sum_apply,piece]; congr 1; apply Finset.sum_congr rfl; intro j _; split_ifs <;> rfl
lemma dcoord (n : Fin 3) (a : Fin 26) (ha : 2 ≤ a.val) : coordV a (ac (raw n)).2 = 0 := by
  have h0 : a ≠ 0 := by omega
  have h1 : a ≠ 1 := by omega
  change (ac (raw n)).2 a = _; dsimp [ac,EX,raw,ra,δ]; simp only [h0,h1,ite_false]; split_ifs <;> norm_num <;> omega
lemma dcoeff (i : Fin 26) (n : Fin 3) : diffCoeff i (ac (raw n)).2 = (if n.val = cyc (sl (i.val+1)) then 1/2 else if n.val = cyc (cyc (sl (i.val+1))) then -1/2 else 0) := by
  have e0 : coordV 0 (ac (raw n)).2 = ((ra (raw n)).a-(ra (raw n)).b)/2 := by change (ac (raw n)).2 0 = _; simp [ac,EX]
  have e1 : coordV 1 (ac (raw n)).2 = Real.sqrt 3*((ra (raw n)).a+(ra (raw n)).b-2*(ra (raw n)).c)/6 := by change (ac (raw n)).2 1 = _; simp [ac,EX]
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold diffCoeff; split
  next h =>
    have he : cyc (sl (i.val+1)) = 1 := by dsimp [sl,cyc]; omega
    rw [he]; simp only [add_apply,smul_apply,smul_eq_mul,e0,e1]; fin_cases n <;> norm_num [ra,raw,δ,cyc] <;> nlinarith
  next h => split
            next h' =>
              have he : cyc (sl (i.val+1)) = 2 := by dsimp [sl,cyc]; omega
              rw [he]; simp only [sub_apply,smul_apply,smul_eq_mul,e0,e1]; fin_cases n <;> norm_num [ra,raw,δ,cyc] <;> nlinarith
            next h' =>
              have he : cyc (sl (i.val+1)) = 0 := by dsimp [sl,cyc]; omega
              rw [he,e0]; fin_cases n <;> norm_num [ra,raw,δ,cyc]
end F4InstantonComplex.RotCert
