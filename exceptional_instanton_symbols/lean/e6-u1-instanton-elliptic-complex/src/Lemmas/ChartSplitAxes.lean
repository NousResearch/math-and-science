import Lemmas.ChartActionOfQuadraticIdeal
namespace E6InstantonComplex
open TensorProduct
noncomputable section
abbrev ChartHalf := Fin 27 → ℂ
def chartD (i : Fin 27) : ℂ := if i.val < 3 then (Real.sqrt 2 : ℂ) else 1
lemma chartD_ne (i : Fin 27) : chartD i ≠ 0 := by unfold chartD; split <;> norm_num
def chartSplitAxes : (ChartHalf × ChartHalf) ≃ₗ[ℂ] ChartAxes where
  toFun p := Fin.append (fun i => (p.1 i + p.2 i) / chartD i) (fun i => Complex.I * (p.2 i - p.1 i) / chartD i)
  invFun v := (fun i => chartD i * (v (Fin.castAdd 27 i) + Complex.I * v (Fin.natAdd 27 i))/2, fun i => chartD i * (v (Fin.castAdd 27 i) - Complex.I * v (Fin.natAdd 27 i))/2)
  left_inv p := by apply Prod.ext <;> funext i <;> simp only [Fin.append_left, Fin.append_right] <;> field_simp [chartD_ne] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  right_inv v := by funext i; induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; field_simp [chartD_ne]; ring
    | right i => simp only [Fin.append_right]; field_simp [chartD_ne]; ring_nf; simp [Complex.I_sq]
  map_add' p q := by funext i; induction i using Fin.addCases <;> simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add,Fin.append_left,Fin.append_right] <;> ring
  map_smul' c p := by funext i; induction i using Fin.addCases <;> simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,Fin.append_left,Fin.append_right,smul_eq_mul,RingHom.id_apply] <;> ring

def chartHolAxis (v : ACoord) : ChartAxes := chartSplitAxes ((fun i => (v i : ℂ)),0)
private lemma chartCotangent_dot (z : PencilC V) (b : ChartAxes) : chartCotangent z b = ∑ i, chartComplexCoords _ z i * b i := by simp [chartCotangent, mul_comm]
lemma chartPair_axis (v : ACoord) (z : PencilC V) : chartPair v z = chartCotangent z (chartHolAxis v) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp [hz,hw]
  | tmul a x =>
    rw [chart_tmul_as_smul,map_smul,map_smul,LinearMap.smul_apply]; apply congrArg (a • ·)
    rw [chartCotangent_dot, Fin.sum_univ_add (a:=27) (b:=27)]
    unfold chartPair
    rw [show pencilReal x = ((1:ℂ) ⊗ₜ[ℝ] x) from rfl,LinearMap.liftBaseChange_tmul,one_smul]
    change (∑ i : Fin 27, (v i : ℂ) * ((x (Fin.castAdd 27 i) : ℂ) - Complex.I * (x (Fin.natAdd 27 i) : ℂ)) / chartD i) = _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _
    change _ = chartComplexCoords _ (pencilReal x) (Fin.castAdd 27 i) * Fin.append _ _ (Fin.castAdd 27 i) + chartComplexCoords _ (pencilReal x) (Fin.natAdd 27 i) * Fin.append _ _ (Fin.natAdd 27 i)
    simp only [Fin.append_left,Fin.append_right,chartComplexCoords_real,Pi.zero_apply,add_zero,zero_sub]; ring
end
end E6InstantonComplex
