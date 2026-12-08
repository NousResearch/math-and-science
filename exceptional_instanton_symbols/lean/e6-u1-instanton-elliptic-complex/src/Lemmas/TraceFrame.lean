import Lemmas.TraceAxisBridge
import Lemmas.CubicIntegerRows
namespace E6InstantonComplex
open DSp
abbrev TFLabel := Fin 52 ⊕ Fin 27
abbrev TFIndex := Fin 54
noncomputable def tfScale (i : TFIndex) := scale (rcReal i)
def tfWeight (i : TFIndex) : ℤ := if (rcReal i).val < 3 then 2 else 1
lemma tfScale_sq (i : TFIndex) : tfScale i ^ 2 = (tfWeight i : ℝ) := by
  unfold tfScale scale tfWeight; split <;> norm_num
lemma tfJordan_mem (u : AC) : jordanMap u ∈ e6u1Subspace := by
  let r := traceAC u / 3
  have ht : traceAC (u - r • unpackA albertOne) = 0 := by
    rw [map_sub,map_smul]; change traceAC u - r * (1+1+1) = 0; dsimp [r]; ring
  have hm : jordanMap (u-r • unpackA albertOne) ∈ e6Subspace := Submodule.subset_span (Or.inr ⟨packA (u-r • unpackA albertOne),ht,rfl⟩)
  have hk : jordanMap (unpackA albertOne) ∈ e6u1Subspace := (show Submodule.span ℝ {kahlerForm} ≤ e6u1Subspace from le_sup_right) (Submodule.subset_span (Set.mem_singleton _))
  have he : u = (u-r • unpackA albertOne)+r • unpackA albertOne := by abel
  rw [he,map_add,map_smul]; exact e6u1Subspace.add_mem ((show e6Subspace ≤ e6u1Subspace from le_sup_left) hm) (e6u1Subspace.smul_mem r hk)
noncomputable def tfPrimal : TFLabel → e6u1Subspace
 | .inl i => (4 / dPairScale (derivPick i) : ℝ) • ⟨derivGen (derivPick i),(show e6Subspace ≤ e6u1Subspace from le_sup_left) (rcMem (.inl i))⟩
 | .inr i => (2:ℝ) • ⟨jordanMap (rawDUnit i),tfJordan_mem _⟩
def tfEntry (k : TFLabel) (a b : TFIndex) : ℤ := match k with
 | .inl i => rcInt2 (.inl i) a b
 | .inr i => if !rcHalf a && rcHalf b then rcJEntry i (rcReal a) (rcReal b) else 0
private lemma tfSplit (i : Fin 54) : (reAlbert (eVec i) = if rcHalf i then albertZero else basisA (rcReal i)) ∧ (imAlbert (eVec i) = if rcHalf i then basisA (rcReal i) else albertZero) := by
  by_cases h : i.val<27
  · have e : realIdx (rcReal i) = i := Fin.ext (Nat.mod_eq_of_lt h)
    have he := re_realIdx (rcReal i); rw [e] at he
    simpa [rcHalf,show ¬27 ≤ i.val by omega] using And.intro he (im_zero i h)
  · have e : imagIdx (rcReal i) = i := by apply Fin.ext; change 27+i.val%27=i.val; omega
    have he := im_imagIdx (rcReal i); rw [e] at he
    simpa [rcHalf,show 27 ≤ i.val by omega] using And.intro (re_zero i (by omega)) he
private lemma tfJEval (a b c : J) : jinner (jmul (packA (rawDUnit a)) (basisA b)) (basisA c) = scale b * scale c / 4 * (rcJEntry a b c : ℝ) := by
  rw [unit_raw,pack_unpack,basis_eval b,basis_eval c,prod_eval,ip_eval]; unfold rcJEntry; ring
lemma tfPrimal_row (k : TFLabel) (t : IncTuple 2) : (tfPrimal k : Form 2) t = tfScale (t.1 0) * tfScale (t.1 1) / 2 * (tfEntry k (t.1 0) (t.1 1) : ℝ) := by
  cases k with
  | inl i =>
    change (4 / dPairScale (derivPick i)) * rcGen (.inl i) t = _
    rw [rcPair]; simp only [tfEntry,rcFactor,tfScale]; change 4 / dPairScale _ * (_ * _ * (dPairScale _ / 8) * _) = _; field_simp [dPairScale_ne]; ring
  | inr i =>
    change 2 * (jinner (jmul _ (reAlbert (eVec _))) (imAlbert (eVec _)) - jinner (jmul _ (imAlbert (eVec _))) (reAlbert (eVec _))) = _
    rw [(tfSplit _).1,(tfSplit _).2,(tfSplit _).2,(tfSplit _).1]
    have ht := t.2 (show (0:Fin 2)<1 by decide)
    cases h0 : rcHalf (t.val 0) <;> cases h1 : rcHalf (t.val 1) <;> simp [tfEntry,h0,h1,tfScale,tfJEval,jmul_zero,jinner_zero_right,jinner_zero_left]
    · ring
    · simp [rcHalf] at h0 h1; omega
end E6InstantonComplex
