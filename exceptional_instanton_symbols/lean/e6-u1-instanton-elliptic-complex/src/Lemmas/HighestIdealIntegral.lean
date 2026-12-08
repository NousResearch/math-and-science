import Lemmas.HighestDeletionBalance
import Lemmas.ChartIntegralAction
namespace E6InstantonComplex.HB
noncomputable section
abbrev basisHalf (i:J) : ChartHalf := Pi.single i (1:ℂ)
def plus (i:IX) : ChartHalf := Fin.addCases (m:=27) (n:=27) basisHalf (fun _ => 0) i
def minus (i:IX) : ChartHalf := Fin.addCases (m:=27) (n:=27) (fun _ => 0) basisHalf i
private lemma split_ax (i:IX) : chartPlus (ax i) = plus i ∧ chartMinus (ax i) = minus i := by
 have e : chartSplitAxes.symm (ax i) = split (Pi.basisFun ℂ IX i) := chartSplitAxes.symm_apply_apply _
 change (chartSplitAxes.symm _).1 = _ ∧ (chartSplitAxes.symm _).2 = _; rw [e]
 induction i using (Fin.addCases (m:=27) (n:=27)) <;> simp only [plus,minus,Fin.addCases_left,Fin.addCases_right] <;> constructor <;> funext j <;> simp only [split,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,Pi.basisFun_apply,basisHalf,Pi.single_apply,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd,Pi.zero_apply] <;> split_ifs <;> first | rfl | omega
def coeff {K : Type*} [Zero K] (M : Matrix J J K) (a b : IX) : K := Fin.addCases (m:=27) (n:=27) (fun i => Fin.addCases (m:=27) (n:=27) (fun _ => 0) (fun j => M i j) b) (fun _ => 0) a
private lemma entry (M:ChartMatrix) (a b : IX) : Matrix.toBilin' M (plus a) (minus b) = coeff M a b := by
 induction a using (Fin.addCases (m:=27) (n:=27)) <;> induction b using (Fin.addCases (m:=27) (n:=27)) <;> simp only [plus,minus,coeff,Fin.addCases_left,Fin.addCases_right,basisHalf,Matrix.toBilin'_single,map_zero,LinearMap.zero_apply]
def ph : TFLabel → ℂ | .inl _ => 1 | .inr _ => Complex.I
lemma coeff_frame (k : TFLabel) (a b : IX) : coeff (chartFrameMatrix k) a b = ph k * ((coeff (chartZM k) a b : ℤ):ℂ) := by
 induction a using (Fin.addCases (m:=27) (n:=27)) <;> induction b using (Fin.addCases (m:=27) (n:=27)) <;> cases k <;> simp only [coeff,ph,chartZM,chartFrameMatrix,Fin.addCases_left,Fin.addCases_right,Int.cast_zero,mul_zero,one_mul]
def pairZ (k:TFLabel) (t:IncTuple 2) : ℤ := coeff (chartZM k) (t.1 0) (t.1 1) - coeff (chartZM k) (t.1 1) (t.1 0)
lemma frame_pair (k : TFLabel) (t : IncTuple 2) : coords 2 (pencilReal (chartFrameForm k)) t = ph k * ((pairZ k t:ℤ):ℂ) := by
 rw [coords_apply,chartFrame_mixed,chartMixed_eval]; simp only [(split_ax _).1,(split_ax _).2,entry,coeff_frame,pairZ,Int.cast_sub,mul_sub]
def colZ (a: IX) (k: TFLabel) (u: Tr) : ℤ := ∑ i : Fin 3, (-1:ℤ)^i.val * (if u.1 i=a then pairZ k (drop u i) else 0)
theorem frame_col (a:IX) (k:TFLabel) (u:Tr) : coords 3 (pencilWedge 2 (highestMixedAxis a) (pencilReal (chartFrameForm k))) u = (fac a * ph k) * ((colZ a k u:ℤ):ℂ) := by
 rw [wedge_ax,colZ]; push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [frame_pair]; by_cases h : u.1 i=a <;> simp [h] <;> ring
end
end E6InstantonComplex.HB
