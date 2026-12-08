import Lemmas.HighestIdealColumns
import Lemmas.ChartFrameMixed
namespace E6InstantonComplex.HB
open E6InstantonComplex
noncomputable section
abbrev IX := Fin 54
abbrev J := Fin 27
def split : ChartAxes ≃ₗ[ℂ] (ChartHalf × ChartHalf) where
  toFun x := (fun i => x (i.castAdd 27), fun i => x (i.natAdd 27))
  invFun x := Fin.append x.1 x.2
  left_inv x := by funext i; induction i using Fin.addCases <;> first | exact Fin.append_left .. | exact Fin.append_right ..
  right_inv x := by apply Prod.ext <;> funext i <;> first | exact Fin.append_left .. | exact Fin.append_right ..
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
def tan := split.trans chartSplitAxes
def ax (i : IX) := tan (Pi.basisFun ℂ IX i)
def coords (n : ℕ) := (chartAltModel n).trans ((chartAltPull tan n).trans (chartAltCoords n))
lemma coords_apply (n) (x : PencilC (Form n)) (t : IncTuple n) : coords n x t = chartAltModel n x (fun i => ax (t.1 i)) := by rw [coords,LinearEquiv.trans_apply,LinearEquiv.trans_apply,chartAltCoords_apply]; rfl
private lemma cot_axis (a : IX) (v : ChartAxes) : chartCotangent (pencilReal (eVec a)) v = v a := by
  have h : chartCotangent (pencilReal (eVec a)) = LinearMap.proj a := by
    apply (Pi.basisFun ℂ IX).ext; intro i
    rw [chartCotangent_real_apply]; by_cases H : a=i <;> simp [eVec,eq_comm,H]
  rw [h]; rfl
abbrev fac (a : IX) := (2 : ℂ) / chartD (rcReal a)
lemma fac_ne (a : IX) : fac a ≠ 0 := div_ne_zero (by norm_num) (chartD_ne _)
private lemma L (i:J) (b:IX) : ax b (i.castAdd 27) + Complex.I * ax b (i.natAdd 27) = (2/chartD i) * (Pi.basisFun ℂ IX b (i.castAdd 27)) := by
 change Fin.append _ _ (i.castAdd 27) + Complex.I * Fin.append _ _ (i.natAdd 27) = _
 rw [Fin.append_left,Fin.append_right]; ring_nf; simp [Complex.I_sq,split]; ring
private lemma T (i:J) (b:IX) : ax b (i.castAdd 27) - Complex.I * ax b (i.natAdd 27) = (2/chartD i) * (Pi.basisFun ℂ IX b (i.natAdd 27)) := by
 change Fin.append _ _ (i.castAdd 27) - Complex.I * Fin.append _ _ (i.natAdd 27) = _
 rw [Fin.append_left,Fin.append_right]; ring_nf; simp [Complex.I_sq,split]; ring
private lemma delta (c : ℂ) (a b : IX) : c * (Pi.basisFun ℂ IX b a) = if b=a then c else 0 := by by_cases h : b=a <;> simp [Pi.basisFun_apply,Pi.single_apply,eq_comm,h]
theorem mixed_ax (a b : IX) : chartCotangent (highestMixedAxis a) (ax b) = if b=a then fac a else 0 := by
  have R (i:J) : rcReal (i.castAdd 27) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have I (i:J) : rcReal (i.natAdd 27) = i := by apply Fin.ext; change (27+i.val)%27=i.val; omega
  induction a using (Fin.addCases (m:=27) (n:=27)) with
  | left i =>
    rw [highestMixedAxis,Fin.addCases_left]
    change chartCotangent (pencilReal (eVec (i.castAdd 27)) + Complex.I • pencilReal (eVec (i.natAdd 27))) (ax b) = _
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,cot_axis,smul_eq_mul,L,fac,R,delta]
  | right i =>
    rw [highestMixedAxis,Fin.addCases_right]
    change chartCotangent (pencilReal (eVec (i.castAdd 27)) - Complex.I • pencilReal (eVec (i.natAdd 27))) (ax b) = _
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,cot_axis,smul_eq_mul,T,fac,I,delta]
end
end E6InstantonComplex.HB
