import Lemmas.TraceProjectionFrame
namespace E6InstantonComplex
private def tfTuple (a b : TFIndex) (hab : a<b) : IncTuple 2 := ⟨![a,b],Fin.strictMono_iff_lt_succ.mpr (fun k => by fin_cases k; exact hab)⟩
private lemma tfTuple_eq (t : IncTuple 2) {a b : TFIndex} (h : a<b) : t=tfTuple a b h ↔ t.1 0=a ∧ t.1 1=b := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨h0,h1⟩; apply Subtype.ext; funext k; fin_cases k <;> assumption
private lemma tfWedge_coord (a b : TFIndex) (t : IncTuple 2) : wedge1 (eVec a) (traceOne (eVec b)) t = (if t.1 0 = a then 1 else 0) * (if t.1 1 = b then 1 else 0) - (if t.1 1 = a then 1 else 0) * (if t.1 0 = b then 1 else 0) := by
  have h0 : (⟨t.1 ∘ Fin.succ,t.2.comp Fin.strictMono_succ⟩ : IncTuple 1) = traceTuple (t.1 1) := by ext k; fin_cases k; rfl
  have h1 : (⟨t.1 ∘ (1:Fin 2).succAbove,t.2.comp (Fin.strictMono_succAbove 1)⟩ : IncTuple 1) = traceTuple (t.1 0) := by ext k; fin_cases k; rfl
  have hv (r s : TFIndex) : eVec r s = if s=r then 1 else 0 := by simp [eVec]
  have he (r s : TFIndex) : traceOne (eVec r) (traceTuple s) = eVec r s := rfl
  simp [wedge1,Fin.sum_univ_two,h0,h1,he,hv,sub_eq_add_neg]; split_ifs <;> norm_num
private lemma tfWedge_lt (a b : TFIndex) (hab : a<b) : wedge1 (eVec a) (traceOne (eVec b)) = EuclideanSpace.single (tfTuple a b hab) 1 := by
  ext t; rw [tfWedge_coord]; change _ = (PiLp.single 2 (tfTuple a b hab) (1:ℝ) : Form 2).ofLp t; simp only [PiLp.single_apply,tfTuple_eq]
  have ht := t.2 (by decide : (0:Fin 2)<1)
  have hs : ¬(t.1 1 = a ∧ t.1 0 = b) := by rintro ⟨r,s⟩; rw [r,s] at ht; exact (lt_asymm hab ht)
  by_cases A : t.1 0 = a <;> by_cases B : t.1 1 = b <;> by_cases C : t.1 1 = a <;> by_cases D : t.1 0 = b <;> simp_all
private lemma tfWedge_swap (a b : TFIndex) : wedge1 (eVec a) (traceOne (eVec b)) = -wedge1 (eVec b) (traceOne (eVec a)) := by ext t; change _ = - (wedge1 _ _ t); rw [tfWedge_coord,tfWedge_coord]; ring
def tfAlt (k : TFLabel) (a b : TFIndex) : ℤ := if a<b then tfEntry k a b else if b<a then -tfEntry k b a else 0
lemma tfAxisPrimal (k : TFLabel) (a b : TFIndex) : inner ℝ (wedge1 (eVec a) (traceOne (eVec b))) (tfPrimal k : Form 2) = tfScale a * tfScale b / 2 * (tfAlt k a b : ℝ) := by
  have hi (a b : TFIndex) (h : a<b) : inner ℝ (wedge1 (eVec a) (traceOne (eVec b))) (tfPrimal k : Form 2) = tfScale a * tfScale b / 2 * (tfEntry k a b : ℝ) := by
    rw [tfWedge_lt _ _ h,EuclideanSpace.inner_single_left]; simp only [map_one,one_mul]; exact tfPrimal_row k (tfTuple a b h)
  rcases lt_trichotomy a b with h|h|h
  · simp [tfAlt,h,hi _ _ h]
  · subst b; rw [tfAlt]; simp only [lt_irrefl,ite_false,Int.cast_zero,mul_zero]
    have he := congrArg (fun w : Form 2 => inner ℝ w (tfPrimal k : Form 2)) (tfWedge_swap a a); simp only [inner_neg_left] at he; linarith
  · rw [tfWedge_swap,inner_neg_left,hi b a h]; simp only [tfAlt,not_lt_of_ge h.le,ite_false,h,ite_true,Int.cast_neg]; ring
private def tfListAlt (l : List TFCoeff) (a b : TFIndex) : ℤ := (l.map (fun c => c.2 * tfAlt c.1 a b)).sum
private lemma tfAxisSynth (l : List TFCoeff) (a b : TFIndex) : inner ℝ (wedge1 (eVec a) (traceOne (eVec b))) (tfSynth l : Form 2) = tfScale a * tfScale b / 2 * (tfListAlt l a b : ℝ) := by
  induction l with
  | nil => simp [tfSynth,tfListAlt]
  | cons c l ih =>
    change inner ℝ _ (((c.2:ℝ) • (tfPrimal c.1 : Form 2)) + (tfSynth l : Form 2)) = _
    rw [inner_add_right,real_inner_smul_right,tfAxisPrimal,ih]; simp only [tfListAlt,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul]; ring
def tfAltDual (k : TFLabel) (a b : TFIndex) : ℤ := tfListAlt (tfInvRow k) a b
lemma tfAxisDual (k : TFLabel) (a b : TFIndex) : inner ℝ (tfDual k : Form 2) (wedge1 (eVec a) (traceOne (eVec b))) = tfScale a * tfScale b / 1728 * (tfAltDual k a b : ℝ) := by
  rw [real_inner_comm]; change inner ℝ _ ((1/864:ℝ) • (tfSynth (tfInvRow k) : Form 2)) = _
  rw [real_inner_smul_right,tfAxisSynth]; unfold tfAltDual; ring
def tfCrossZ (i j a b : TFIndex) : ℤ := ∑ k : TFLabel, tfAlt k i b * tfAltDual k a j
lemma tfCrossAxis (i j a b : TFIndex) : inner ℝ (traceCross (traceAxis a b)) (traceAxis i j) = tfScale i * tfScale j * tfScale a * tfScale b / 3456 * (tfCrossZ i j a b : ℝ) := by
  rw [traceAxis,traceAxis,tfCross]; simp only [tfAxisPrimal,tfAxisDual,tfCrossZ,Int.cast_sum,Int.cast_mul,Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
end E6InstantonComplex
