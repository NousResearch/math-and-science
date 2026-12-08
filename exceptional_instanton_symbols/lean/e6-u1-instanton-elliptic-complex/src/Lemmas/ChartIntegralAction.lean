import Lemmas.ChartMatrixAction
import Lemmas.DerivIntegerModel
namespace E6InstantonComplex
open DSp
noncomputable section
abbrev ChartZMatrix := Matrix (Fin 27) (Fin 27) ℤ
def chartZS (j : Fin 27) : ChartZMatrix := fun a b => dzRead a (dzJordan (dzUnit j) (dzUnit b))
def chartZPoly {A : Type} [Ring A] (s : A) := s^4 + 6 • s^3 + 23 • s^2 + 66 • s + 96 • 1
def chartZM (k : TFLabel) : ChartZMatrix := match k with
 | .inl n => fun i j => entry (derivPick n).1 (derivPick n).2 i j
 | .inr n => rcJEntry n
private def phase : TFLabel → ℂ | .inl _ => 1 | .inr _ => Complex.I
lemma chartFrameMatrix_phase (k : TFLabel) : chartFrameMatrix k = phase k • (Int.castRingHom ℂ).mapMatrix (chartZM k) := by cases k <;> ext i j <;> simp [chartFrameMatrix,chartZM,phase] <;> rfl
lemma chartZS_real (j : Fin 27) : LinearMap.toMatrixAlgEquiv' (chartSL j) = (Int.castRingHom ℝ).mapMatrix (chartZS j) := by
  ext a b; change LinearMap.toMatrix' (chartSL j) a b = ((chartZS j a b:ℤ):ℝ)
  rw [LinearMap.toMatrix'_apply]; change (2:ℕ) • dReadL a (prodL (packA (rawDUnit j)) (rawDUnit b)) = _
  rw [dzUnit_real,dzUnit_real,← Nat.cast_smul_eq_nsmul ℝ]; norm_num only [Nat.cast_ofNat]; rw [←map_smul,dzJordan_real,dzRead_real]; rfl
private lemma polyMap {A B:Type} [ra : Ring A] [rb : Ring B] (f : A →+* B) (s : A) : f (chartZPoly s) = chartZPoly (f s) := by simp only [chartZPoly,map_add,map_pow,map_nsmul,map_one]
private lemma polyReal (j : Fin 27) (neg : Bool) : LinearMap.toMatrixAlgEquiv' (chartPoly (if neg then -chartSL j else chartSL j)) = (Int.castRingHom ℝ).mapMatrix (chartZPoly (if neg then -chartZS j else chartZS j)) := by
  let f : Module.End ℝ ACoord →+* Matrix (Fin 27) (Fin 27) ℝ := LinearMap.toMatrixAlgEquiv'.toRingEquiv.toRingHom
  change f (chartZPoly _) = _; rw [polyMap,polyMap]; congr 1; cases neg <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_neg]; all_goals first | exact chartZS_real j | exact congrArg Neg.neg (chartZS_real j)
private lemma half_col (r : ACoord ≃ₗ[ℝ] ACoord) (a b : Fin 27) : LinearMap.toMatrix' (chartHalfChange r).toLinearMap a b = (r (Pi.single b 1) a : ℝ) := by
  rw [LinearMap.toMatrix'_apply]
  have he : (Pi.single b (1:ℂ) : ChartHalf) = fun i => (((Pi.single b (1:ℝ) : ACoord) i):ℂ) := by funext i; simp [Pi.single_apply,apply_ite]
  change chartHalfChange r (Pi.single b 1) a = _; rw [he,chartHalfChange_real]
lemma chartNormalized_matrix (j : Fin 27) (hj : 11 ≤ j.val) (neg : Bool) : let r := chartNormalized j hj; LinearMap.toMatrix' (chartHalfChange (if neg then r.symm else r)).toLinearMap = (1/96:ℂ) • (Int.castRingHom ℂ).mapMatrix (chartZPoly (if neg then -chartZS j else chartZS j)) := by
  dsimp only; ext a b; rw [half_col]
  have he := congrFun (congrFun (polyReal j neg) a) b
  change (chartPoly (if neg then -chartSL j else chartSL j)) (Pi.single b 1) a = ((chartZPoly (if neg then -chartZS j else chartZS j) a b:ℤ):ℝ) at he
  cases neg <;> simp only [Bool.false_eq_true,ite_false,ite_true,chartNormalized_apply,chartNormalized_symm,←chartPoly_apply,Pi.smul_apply,smul_eq_mul] at * <;> rw [he] <;> push_cast <;> rfl
private lemma intFrameMem (k : TFLabel) : (Int.castRingHom ℂ).mapMatrix (chartZM k) ∈ Submodule.span ℂ (Set.range chartFrameMatrix) := by
  apply (Submodule.smul_mem_iff _ (show phase k ≠ 0 by cases k <;> simp [phase])).mp; rw [←chartFrameMatrix_phase]; exact Submodule.subset_span ⟨k,rfl⟩
/-- A purely integer span-containment check suffices. -/
theorem chartElementary_of_integer (j : Fin 27) (hj : 11 ≤ j.val) (h : ∀ k, (chartZPoly (chartZS j)).transpose * chartZM k * chartZPoly (-chartZS j) ∈ Submodule.span ℤ (Set.range chartZM)) : HasElementaryPencilAction j := by
  let F : ChartZMatrix →+* ChartMatrix := (Int.castRingHom ℂ).mapMatrix
  let P := Submodule.span ℂ (Set.range chartFrameMatrix)
  have hm (m : ChartZMatrix) (hm : m ∈ Submodule.span ℤ (Set.range chartZM)) : F m ∈ P := by
    induction hm using Submodule.span_induction with
    | mem _ h => obtain ⟨k,rfl⟩ := h; exact intFrameMem k
    | zero => simp
    | add _ _ _ _ hi hj => simpa only [map_add] using P.add_mem hi hj
    | smul a m _ hi => rw [map_zsmul]; exact P.toAddSubgroup.zsmul_mem hi a
  apply chartElementary_of_matrix j hj; intro k; dsimp only
  rw [show LinearMap.toMatrix' (chartHalfChange (chartNormalized j hj)).toLinearMap = _ from chartNormalized_matrix j hj false,show LinearMap.toMatrix' (chartHalfChange (chartNormalized j hj).symm).toLinearMap = _ from chartNormalized_matrix j hj true,chartFrameMatrix_phase]
  simp only [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul]; apply P.smul_mem; apply P.smul_mem; apply P.smul_mem
  have he := hm _ (h k); rw [map_mul,map_mul] at he; exact he
end
end E6InstantonComplex
