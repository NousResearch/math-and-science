import Lemmas.TraceSparseGram
namespace E6InstantonComplex
set_option maxRecDepth 7000
abbrev TFCoeff := TFLabel × ℤ
def tfInvRow (i : TFLabel) : List TFCoeff := match i with
 | .inl n => [(i,if n.val < 24 then 36 else 9)]
 | .inr n => if n.val < 3 then [(i,72),(.inr 0,-16),(.inr 1,-16),(.inr 2,-16)] else [(i,36)]
noncomputable def tfSynth (l : List TFCoeff) : e6u1Subspace := (l.map fun c => (c.2:ℝ) • tfPrimal c.1).sum
noncomputable def tfDual (i : TFLabel) : e6u1Subspace := (1/864:ℝ) • tfSynth (tfInvRow i)
private lemma tfInvCheck : ∀ i j : TFLabel, ((tfInvRow i).map (fun c => c.2 * tfG j c.1)).sum = (if i=j then 864 else 0) := by decide +kernel
private lemma tfSynth_inner (hg : ∀ i j, inner ℝ (tfPrimal i) (tfPrimal j) = (tfG i j : ℝ)) (j : TFLabel) (l : List TFCoeff) : inner ℝ (tfPrimal j) (tfSynth l) = (((l.map (fun c => c.2 * tfG j c.1)).sum : ℤ) : ℝ) := by
  induction l with
  | nil => simp [tfSynth]
  | cons c l ih => simp only [tfSynth,List.map_cons,List.sum_cons,inner_add_right] at *; rw [real_inner_smul_right (tfPrimal j) (tfPrimal c.1) (c.2:ℝ),hg,ih]; push_cast; ring
lemma tfBiorth_of_gram (hg : ∀ i j, inner ℝ (tfPrimal i) (tfPrimal j) = (tfG i j : ℝ)) (i j : TFLabel) : inner ℝ (tfPrimal j) (tfDual i) = if i=j then 1 else 0 := by
  rw [tfDual,real_inner_smul_right (tfPrimal j) (tfSynth _) (1/864:ℝ),tfSynth_inner hg,tfInvCheck]; split <;> norm_num
lemma tfReconstruct_of_gram (hg : ∀ i j, inner ℝ (tfPrimal i) (tfPrimal j) = (tfG i j : ℝ)) (a : e6u1Subspace) : ∑ i, inner ℝ a (tfPrimal i) • tfDual i = a := by
  have h (i j : TFLabel) : inner ℝ (tfDual i) (tfPrimal j) = if i=j then 1 else 0 := (real_inner_comm _ _).trans (tfBiorth_of_gram hg _ _)
  have hi : LinearIndependent ℝ tfDual := Fintype.linearIndependent_iff.mpr (by
    intro c hc j
    have ht := congrArg (fun w : e6u1Subspace => inner ℝ w (tfPrimal j)) hc
    change inner ℝ (∑ i, c i • tfDual i) (tfPrimal j) = inner ℝ (0 : e6u1Subspace) (tfPrimal j) at ht
    rw [sum_inner,inner_zero_left] at ht
    simp_rw [fun i => real_inner_smul_left (tfDual i) (tfPrimal j) (c i),h] at ht
    simpa [mul_ite] using ht)
  have hcard : Fintype.card TFLabel = Module.finrank ℝ e6u1Subspace := by rw [albertRanks.2]; norm_num [TFLabel]
  let b := basisOfLinearIndependentOfCardEqFinrank hi hcard
  have hb (i : TFLabel) : b i = tfDual i := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi hcard) i
  let P : Module.End ℝ e6u1Subspace := ∑ i, ((innerₛₗ ℝ (tfPrimal i)).smulRight (tfDual i))
  have hp (w : e6u1Subspace) : P w = ∑ i, inner ℝ w (tfPrimal i) • tfDual i := by
    simp only [P,LinearMap.sum_apply,LinearMap.smulRight_apply]; apply Finset.sum_congr rfl; intro i _; exact congrArg (· • tfDual i) (real_inner_comm w (tfPrimal i))
  have hp' : P = LinearMap.id := b.ext (by intro j; rw [hb,hp]; simp [h,ite_smul])
  simp only [← hp,hp',LinearMap.id_apply]
end E6InstantonComplex
