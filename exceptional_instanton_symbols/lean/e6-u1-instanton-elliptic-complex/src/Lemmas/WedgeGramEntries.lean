import Lemmas.TraceFrame
import Lemmas.WedgeComponent
namespace E6InstantonComplex
open AxisCAR
noncomputable section
set_option maxRecDepth 8000
abbrev WGLabel := Fin 54 × TFLabel
def wgEntry (k : TFLabel) (a b : Fin 54) : ℤ := if a < b then tfEntry k a b else if b < a then -tfEntry k b a else 0
def wgCross (i j : Fin 54) (k l : TFLabel) : ℤ := ∑ r : Fin 54, tfWeight r * wgEntry k i r * wgEntry l j r
lemma wgContraction (k : TFLabel) (i r : Fin 54) : ((wedge1 (k := 1) (eVec i)).adjoint (tfPrimal k : Form 2)) (s1 r) = tfScale i * tfScale r / 2 * (wgEntry k i r : ℝ) := by
  rw [del1]; unfold wgEntry; split_ifs <;> simp only [tfPrimal_row,s2_at0,s2_at1,Int.cast_neg,Int.cast_zero,mul_zero]
  ring
private def singletonEquiv : Fin 54 ≃ IncTuple 1 where
  toFun := s1
  invFun t := t.1 0
  left_inv _ := rfl
  right_inv _ := (tuple1_eq.mpr rfl).symm
lemma wgContractionGram (i j : Fin 54) (k l : TFLabel) : inner ℝ ((wedge1 (k := 1) (eVec i)).adjoint (tfPrimal k : Form 2)) ((wedge1 (k := 1) (eVec j)).adjoint (tfPrimal l : Form 2)) = tfScale i * tfScale j / 4 * (wgCross i j k l : ℝ) := by
  rw [PiLp.inner_apply,← singletonEquiv.sum_comp]; simp only [Real.inner_apply]
  simp only [wgCross,Int.cast_sum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
  simp only [show singletonEquiv r = s1 r from rfl, wgContraction,Int.cast_mul,←tfScale_sq]; ring
lemma wgBasisEntry (i j : Fin 54) (k l : TFLabel) : inner ℝ (wgC (Pi.single j (tfPrimal k)) i) (tfPrimal l) = (if i = j then inner ℝ (tfPrimal k) (tfPrimal l) else 0) - tfScale i * tfScale j / 4 * (wgCross i j k l : ℝ) := by
  have hw : wgSynthesis (Pi.single j (tfPrimal k)) = wedgeGramSlice j (tfPrimal k) := by rw [wgSyn_apply]; simp [Pi.single_apply,apply_ite]
  change inner ℝ ((wedgeGramSlice i).adjoint (wgSynthesis _)) _ = _
  rw [hw,LinearMap.adjoint_inner_left]
  change inner ℝ (wedge1 (eVec j) (tfPrimal k : Form 2)) (wedge1 (eVec i) (tfPrimal l : Form 2)) = _
  rw [← (wedge1 (eVec i)).adjoint_inner_left]
  have he := wedgeMixedCAR (eVec j) (tfPrimal k : Form 2) i
  have he' := congrArg (fun z : Form 2 => inner ℝ z (tfPrimal l : Form 2)) he
  simp only [inner_add_left,real_inner_smul_left,e_apply] at he'
  rw [← (wedge1 (eVec j)).adjoint_inner_right ((wedge1 (k := 1) (eVec i)).adjoint (tfPrimal k : Form 2)) (tfPrimal l : Form 2),wgContractionGram] at he'
  change _ = (if i = j then inner ℝ (tfPrimal k : Form 2) (tfPrimal l : Form 2) else 0) - _
  by_cases h : i = j <;> simp only [h,ite_true,ite_false,one_mul,zero_mul] at he' ⊢ <;> linarith
end
end E6InstantonComplex
