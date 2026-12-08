import Lemmas.TraceDual
import Lemmas.WedgeGramEntries
namespace E6InstantonComplex
noncomputable section
set_option maxRecDepth 8000
abbrev WGGramOK := ∀ i j, inner ℝ (tfPrimal i) (tfPrimal j) = (tfG i j : ℝ)
def wgDualCross (i j : Fin 54) (k l : TFLabel) : ℤ := ((tfInvRow l).map (fun c => c.2 * wgCross i j k c.1)).sum
def wgMatrixInt : Matrix WGLabel WGLabel ℤ := Matrix.of fun u v => (if u=v then 3456 else 0) - tfWeight v.1 * wgDualCross u.1 v.1 v.2 u.2
def wgAxis (u : WGLabel) : WGDomain := tfScale u.1 • Pi.single u.1 (tfPrimal u.2)
lemma wgScale_ne (i : Fin 54) : tfScale i ≠ 0 := by unfold tfScale DSp.scale; split <;> positivity
lemma wgInnerDual (hg : WGGramOK) (i j : Fin 54) (k l : TFLabel) : inner ℝ (wgC (Pi.single j (tfPrimal k)) i) (tfDual l) = (if i = j ∧ l = k then 1 else 0) - tfScale i * tfScale j / 3456 * (wgDualCross i j k l : ℝ) := by
  let a := wgC (Pi.single j (tfPrimal k)) i
  let b : e6u1Subspace := if i=j then tfPrimal k else 0
  have he (t : TFLabel) : inner ℝ (a-b) (tfPrimal t) = -(tfScale i * tfScale j / 4) * (wgCross i j k t : ℝ) := by
    rw [inner_sub_left,wgBasisEntry]; by_cases h : i=j <;> simp [b,h]
  have hs (L : List TFCoeff) : inner ℝ (a-b) (tfSynth L) = -(tfScale i * tfScale j / 4) * (((L.map fun c => c.2 * wgCross i j k c.1).sum : ℤ) : ℝ) := by
    induction L with
    | nil => simp [tfSynth]
    | cons c L ih => simp only [tfSynth,List.map_cons,List.sum_cons,inner_add_right] at *; rw [real_inner_smul_right (a-b) (tfPrimal c.1) (c.2:ℝ),he,ih]; push_cast; ring
  have hx := hs (tfInvRow l)
  have hd : inner ℝ (a-b) (tfDual l) = -(tfScale i * tfScale j / 3456) * (wgDualCross i j k l : ℝ) := by
    rw [tfDual,real_inner_smul_right (a-b) (tfSynth _) (1/864:ℝ),hx]; unfold wgDualCross; ring
  rw [inner_sub_left] at hd
  have hb : inner ℝ b (tfDual l) = if i=j ∧ l=k then 1 else 0 := by by_cases h : i=j <;> simp [b,h,tfBiorth_of_gram hg]
  rw [hb] at hd; linarith
lemma wgScaledEntry (hg : WGGramOK) (u v : WGLabel) : inner ℝ (wgC (wgAxis v) u.1) (tfDual u.2) = tfScale u.1 / 3456 * (wgMatrixInt u v : ℝ) := by
  simp only [wgAxis,map_smul,Pi.smul_apply]
  rw [real_inner_smul_left (wgC (Pi.single v.1 (tfPrimal v.2)) u.1) (tfDual u.2) (tfScale v.1),wgInnerDual hg]
  simp only [wgMatrixInt,Matrix.of_apply,Int.cast_sub,Int.cast_mul,←tfScale_sq]
  by_cases h : u=v
  · subst v; simp; ring
  · have hn : ¬(u.1=v.1 ∧ u.2=v.2) := fun he => h (Prod.ext he.1 he.2)
    simp [h,hn]; ring
end
end E6InstantonComplex
