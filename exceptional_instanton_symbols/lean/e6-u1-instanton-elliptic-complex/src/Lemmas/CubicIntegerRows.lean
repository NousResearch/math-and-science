import Lemmas.ReducedCubicCoordinates
namespace E6InstantonComplex
open DSp
abbrev rcReal (i : Fin 54) : J := ⟨i.val%27,Nat.mod_lt _ (by decide)⟩
def rcHalf (i : Fin 54) := decide (27 ≤ i.val)
private lemma rcVecSplit (i : Fin 54) : (reAlbert (eVec i) = if rcHalf i then albertZero else basisA (rcReal i)) ∧ (imAlbert (eVec i) = if rcHalf i then basisA (rcReal i) else albertZero) := by
  by_cases h : i.val<27
  · have e : realIdx (rcReal i) = i := Fin.ext (Nat.mod_eq_of_lt h)
    have he := re_realIdx (rcReal i); rw [e] at he
    simpa [rcHalf,show ¬27 ≤ i.val by omega] using And.intro he (im_zero i h)
  · have e : imagIdx (rcReal i) = i := by apply Fin.ext; change 27+i.val%27=i.val; omega
    have he := im_imagIdx (rcReal i); rw [e] at he
    simpa [rcHalf,show 27 ≤ i.val by omega] using And.intro (re_zero i (by omega)) he
def rcJEntry (a b c : J) : ℤ := ip (prod (unit a) (unit b)) (unit c)
private lemma rcJEval (a b c : J) : jinner (jmul (packA (rawDUnit a)) (basisA b)) (basisA c) = scale b * scale c / 4 * (rcJEntry a b c : ℝ) := by
  rw [unit_raw,pack_unpack,basis_eval b,basis_eval c,prod_eval,ip_eval]; unfold rcJEntry; ring
def rcInt2 (j : RCLabel) (a b : Fin 54) : ℤ :=
  match j with
  | .inl i => let p := derivPick i; if rcHalf a = rcHalf b then entry p.1 p.2 (rcReal a) (rcReal b) else 0
  | .inr i => if !rcHalf a && rcHalf b then (if i.val<2 then rcJEntry i.castSucc (rcReal a) (rcReal b) - rcJEntry 2 (rcReal a) (rcReal b) else rcJEntry i.succ (rcReal a) (rcReal b)) else 0
noncomputable def rcFactor : RCLabel → ℝ
 | .inl i => scale (derivPick i).1 * scale (derivPick i).2 / 8
 | .inr _ => 1/4
private lemma rcDPair (p : DPair) (t : IncTuple 2) : derivGen p t = scale (rcReal (t.1 0)) * scale (rcReal (t.1 1)) * (scale p.1 * scale p.2 / 8) * (if rcHalf (t.1 0) = rcHalf (t.1 1) then (entry p.1 p.2 (rcReal (t.1 0)) (rcReal (t.1 1)) : ℝ) else 0) := by
  change jinner (jderiv _ _ (reAlbert (eVec _))) (reAlbert (eVec _)) + jinner (jderiv _ _ (imAlbert (eVec _))) (imAlbert (eVec _)) = _
  rw [(rcVecSplit _).1,(rcVecSplit _).1,(rcVecSplit _).2,(rcVecSplit _).2]
  cases rcHalf (t.val 0) <;> cases rcHalf (t.val 1) <;> simp [eval_basis,jderiv_zero,jinner_zero_right,jinner_zero_left] <;> ring_nf <;> simp
private lemma rcJPair (k : J) (t : IncTuple 2) : iJordanForm (packA (rawDUnit k)) t = scale (rcReal (t.1 0)) * scale (rcReal (t.1 1)) / 4 * (if !rcHalf (t.1 0) && rcHalf (t.1 1) then (rcJEntry k (rcReal (t.1 0)) (rcReal (t.1 1)) : ℝ) else 0) := by
  change jinner (jmul _ (reAlbert (eVec _))) (imAlbert (eVec _)) - jinner (jmul _ (imAlbert (eVec _))) (reAlbert (eVec _)) = _
  rw [(rcVecSplit _).1,(rcVecSplit _).2,(rcVecSplit _).2,(rcVecSplit _).1]
  have ht := t.2 (show (0:Fin 2)<1 by decide)
  cases h0 : rcHalf (t.val 0) <;> cases h1 : rcHalf (t.val 1) <;> simp [rcJEval,jmul_zero,jinner_zero_right,jinner_zero_left]
  simp [rcHalf] at h0 h1; omega
lemma rcPair (j : RCLabel) (t : IncTuple 2) : rcGen j t = scale (rcReal (t.1 0)) * scale (rcReal (t.1 1)) * rcFactor j * (rcInt2 j (t.1 0) (t.1 1) : ℝ) := by
  cases j with
  | inl i => simpa [rcGen,rcFactor,rcInt2,apply_ite] using rcDPair (derivPick i) t
  | inr i =>
    by_cases h : i.val < 2
    · simp only [rcGen,rcJordan,h,ite_true,map_sub]; change iJordanForm _ t - iJordanForm _ t = _
      rw [rcJPair,rcJPair]; simp only [rcFactor,rcInt2,h,ite_true]; split_ifs <;> push_cast <;> ring
    · simp only [rcGen,rcJordan,h,ite_false]; change iJordanForm _ t = _
      rw [rcJPair]; simp only [rcFactor,rcInt2,h,ite_false]; split_ifs <;> push_cast <;> ring
end E6InstantonComplex
