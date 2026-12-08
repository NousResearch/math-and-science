import Lemmas.AltCF
import Lemmas.ScaleReal
namespace F4Sp3Sp1InstantonComplex
noncomputable section
abbrev lo (j : Fin 14) : Fin 28 := Fin.castAdd 14 j
abbrev hi (j : Fin 14) : Fin 28 := Fin.natAdd 14 j
abbrev sc (j : Fin 14) : ℂ := (pscale j : ℂ)
theorem sc_ne (j : Fin 14) : sc j ≠ 0 := by apply Complex.ofReal_ne_zero.mpr; unfold pscale; split_ifs <;> positivity
private lemma inv_id (s x y : ℂ) (hs : s ≠ 0) : (s*(x+y)+Complex.I*(Complex.I*s*(y-x)))/(2*s)=x ∧ (s*(x+y)-Complex.I*(Complex.I*s*(y-x)))/(2*s)=y ∧ s*((x+Complex.I*y)/(2*s)+(x-Complex.I*y)/(2*s))=x ∧ Complex.I*s*((x-Complex.I*y)/(2*s)-(x+Complex.I*y)/(2*s))=y := by
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [hs] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
private def fw (x : CV) := Fin.append (fun j => sc j * (x (lo j) + x (hi j))) (fun j => Complex.I * sc j * (x (hi j) - x (lo j)))
def splitE : CV ≃ₗ[ℂ] CV where
  toFun := fw
  invFun y := Fin.append (fun j => (y (lo j) + Complex.I * y (hi j))/(2 * sc j)) (fun j => (y (lo j) - Complex.I * y (hi j))/(2 * sc j))
  left_inv x := by funext i; induction i using Fin.addCases (m:=14) (n:=14) with
    | left j => simp only [fw,lo,hi,Fin.append_left,Fin.append_right]; exact (inv_id _ _ _ (sc_ne j)).1
    | right j => simp only [fw,lo,hi,Fin.append_left,Fin.append_right]; exact (inv_id _ _ _ (sc_ne j)).2.1
  right_inv x := by funext i; induction i using Fin.addCases (m:=14) (n:=14) with
    | left j => simp only [fw,lo,hi,Fin.append_left,Fin.append_right]; exact (inv_id _ _ _ (sc_ne j)).2.2.1
    | right j => simp only [fw,lo,hi,Fin.append_left,Fin.append_right]; exact (inv_id _ _ _ (sc_ne j)).2.2.2
  map_add' x y := by funext i; induction i using Fin.addCases (m:=14) (n:=14) <;> simp only [fw,Pi.add_apply,Fin.append_left,Fin.append_right] <;> ring
  map_smul' c x := by funext i; induction i using Fin.addCases (m:=14) (n:=14) <;> simp only [fw,Pi.smul_apply,smul_eq_mul,Fin.append_left,Fin.append_right,RingHom.id_apply] <;> ring
def eps (i : Fin 28) : ℤ := if i.val < 14 then -1 else 1
theorem col_values : (∀ (i j : Fin 14), lo i ≠ hi j) ∧ (∀ j, ix14 (lo j) = j ∧ ix14 (hi j) = j ∧ eps (lo j) = -1 ∧ eps (hi j) = 1) := by decide +kernel
private lemma splitE_lo (x : CV) (i : Fin 14) : splitE x (lo i) = sc i * (x (lo i) + x (hi i)) := by change fw x (lo i) = _; simp only [fw,lo,Fin.append_left]
private lemma splitE_hi (x : CV) (i : Fin 14) : splitE x (hi i) = Complex.I * sc i * (x (hi i) - x (lo i)) := by change fw x (hi i) = _; simp only [fw,hi,Fin.append_right]
theorem splitE_col (i : Fin 28) : splitE (cb i) = sc (ix14 i) • (cb (lo (ix14 i)) + ((eps i : ℂ) * Complex.I) • cb (hi (ix14 i))) := by
  have hn := col_values.1
  have hn' (i j : Fin 14) : hi i ≠ lo j := (hn j i).symm
  funext r; induction i using Fin.addCases (m:=14) (n:=14) <;> rename_i i <;> induction r using Fin.addCases (m:=14) (n:=14) <;> rename_i j
  all_goals first | rw [splitE_lo] | rw [splitE_hi]
  all_goals simp only [(col_values.2 i).1,(col_values.2 i).2.1,(col_values.2 i).2.2.1,(col_values.2 i).2.2.2,cb,Pi.basisFun_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,ite_eq_right (hn j i),ite_eq_right (hn' j i),lo,hi]
  all_goals have hl : Fin.castAdd 14 j = Fin.castAdd 14 i ↔ j=i := Fin.castAdd_inj
  all_goals have hh : Fin.natAdd 14 j = Fin.natAdd 14 i ↔ j=i := Fin.natAdd_inj 14
  all_goals by_cases h : j=i <;> simp only [hl,hh,h,ite_false,ite_true,Int.cast_one,Int.cast_neg] <;> subst_vars <;> ring
end
end F4Sp3Sp1InstantonComplex
