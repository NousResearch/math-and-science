import Lemmas.TransportAlt
namespace E6Su6Sp1InstantonComplex
noncomputable section
abbrev trLo (j : Fin 20) : Fin 40 := Fin.castAdd 20 j
abbrev trHi (j : Fin 20) : Fin 40 := Fin.natAdd 20 j
private lemma inv_id (x y : ℂ) : ((x+y)+Complex.I*(Complex.I*(y-x)))/2=x ∧ ((x+y)-Complex.I*(Complex.I*(y-x)))/2=y ∧ ((x+Complex.I*y)/2+(x-Complex.I*y)/2)=x ∧ Complex.I*((x-Complex.I*y)/2-(x+Complex.I*y)/2)=y := by
  refine ⟨?_,?_,?_,?_⟩ <;> ring_nf <;> simp [Complex.I_sq] <;> ring
private def fw (x : CV) := Fin.append (fun j => x (trLo j) + x (trHi j)) (fun j => Complex.I * (x (trHi j) - x (trLo j)))
def splitE : CV ≃ₗ[ℂ] CV where
  toFun := fw
  invFun y := Fin.append (fun j => (y (trLo j) + Complex.I * y (trHi j))/2) (fun j => (y (trLo j) - Complex.I * y (trHi j))/2)
  left_inv x := by funext i; induction i using Fin.addCases (m:=20) (n:=20) with
    | left j => simp only [fw,trLo,trHi,Fin.append_left,Fin.append_right]; exact (inv_id _ _).1
    | right j => simp only [fw,trLo,trHi,Fin.append_left,Fin.append_right]; exact (inv_id _ _).2.1
  right_inv x := by funext i; induction i using Fin.addCases (m:=20) (n:=20) with
    | left j => simp only [fw,trLo,trHi,Fin.append_left,Fin.append_right]; exact (inv_id _ _).2.2.1
    | right j => simp only [fw,trLo,trHi,Fin.append_left,Fin.append_right]; exact (inv_id _ _).2.2.2
  map_add' x y := by funext i; induction i using Fin.addCases (m:=20) (n:=20) <;> simp only [fw,Pi.add_apply,Fin.append_left,Fin.append_right] <;> ring
  map_smul' c x := by funext i; induction i using Fin.addCases (m:=20) (n:=20) <;> simp only [fw,Pi.smul_apply,smul_eq_mul,Fin.append_left,Fin.append_right,RingHom.id_apply] <;> ring
def trEps (i : Fin 40) : ℤ := if i.val < 20 then -1 else 1
private theorem col_values : (∀ (i j : Fin 20), trLo i ≠ trHi j) ∧ (∀ j, ix20 (trLo j) = j ∧ ix20 (trHi j) = j ∧ trEps (trLo j) = -1 ∧ trEps (trHi j) = 1) := by decide +kernel
private lemma splitE_lo (x : CV) (i : Fin 20) : splitE x (trLo i) = x (trLo i) + x (trHi i) := by change fw x (trLo i) = _; simp only [fw,trLo,Fin.append_left]
private lemma splitE_hi (x : CV) (i : Fin 20) : splitE x (trHi i) = Complex.I * (x (trHi i) - x (trLo i)) := by change fw x (trHi i) = _; simp only [fw,trHi,Fin.append_right]
theorem splitE_col (i : Fin 40) : splitE (cb i) = cb (trLo (ix20 i)) + ((trEps i : ℂ) * Complex.I) • cb (trHi (ix20 i)) := by
  have hn := col_values.1
  have hn' (i j : Fin 20) : trHi i ≠ trLo j := (hn j i).symm
  funext r; induction i using Fin.addCases (m:=20) (n:=20) <;> rename_i i <;> induction r using Fin.addCases (m:=20) (n:=20) <;> rename_i j
  all_goals first | rw [splitE_lo] | rw [splitE_hi]
  all_goals simp only [(col_values.2 i).1,(col_values.2 i).2.1,(col_values.2 i).2.2.1,(col_values.2 i).2.2.2,cb,Pi.basisFun_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,ite_eq_right (hn j i),ite_eq_right (hn' j i),trLo,trHi]
  all_goals have hl : Fin.castAdd 20 j = Fin.castAdd 20 i ↔ j=i := Fin.castAdd_inj
  all_goals have hh : Fin.natAdd 20 j = Fin.natAdd 20 i ↔ j=i := Fin.natAdd_inj 20
  all_goals by_cases h : j=i <;> simp only [hl,hh,h,ite_false,ite_true,Int.cast_one,Int.cast_neg] <;> subst_vars <;> ring
end
end E6Su6Sp1InstantonComplex
