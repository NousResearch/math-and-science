import Lemmas.ChartMixedPull
namespace E6InstantonComplex
open DSp
noncomputable section
set_option maxRecDepth 8000
def chartFrameMatrix (k : TFLabel) : ChartMatrix := match k with
 | .inl n => fun i j => (entry (derivPick n).1 (derivPick n).2 i j : ℤ)
 | .inr n => fun i j => Complex.I * (rcJEntry n i j : ℤ)
private def pc (a : Fin 54) : ℂ := if rcHalf a then Complex.I else 1
private def mc (a : Fin 54) : ℂ := if rcHalf a then -Complex.I else 1
private abbrev sb (a : Fin 54) := Pi.basisFun ℂ (Fin 54) a
private lemma splitBasis (a : Fin 54) : chartPlus (sb a) = ((tfScale a:ℂ)*pc a/2) • (Pi.single (rcReal a) (1:ℂ)) ∧ chartMinus (sb a) = ((tfScale a:ℂ)*mc a/2) • (Pi.single (rcReal a) (1:ℂ)) := by
  have ident (i:Fin 27) : chartD i = (scale i : ℂ) := by unfold chartD scale; split <;> norm_num
  have pl (a : Fin 54) (i : Fin 27) : chartPlus (sb a) i = chartD i * (sb a (Fin.castAdd 27 i) + Complex.I * sb a (Fin.natAdd 27 i)) / 2 := rfl
  have mi (a : Fin 54) (i : Fin 27) : chartMinus (sb a) i = chartD i * (sb a (Fin.castAdd 27 i) - Complex.I * sb a (Fin.natAdd 27 i)) / 2 := rfl
  induction a using (Fin.addCases (m:=27) (n:=27)) with
  | left a =>
    have hr : rcReal (Fin.castAdd 27 a) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    have hh : rcHalf (Fin.castAdd 27 a) = false := by change decide (27 ≤ a.val) = false; simp [show ¬27 ≤ a.val by omega]
    constructor <;> funext i <;> first | rw [pl] | rw [mi]
    all_goals simp only [tfScale,pc,mc,hr,hh,Bool.false_eq_true,ite_false,ident,sb,Pi.basisFun_apply,Pi.smul_apply,smul_eq_mul,ident,Pi.single_apply,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
    all_goals split_ifs <;> first | (exfalso; omega) | (try rw [Fin.ext (show i.val=a.val by omega)]; ring)
    all_goals simp
  | right a =>
    have hr : rcReal (Fin.natAdd 27 a) = a := by apply Fin.ext; change (27+a.val)%27=a.val; omega
    have hh : rcHalf (Fin.natAdd 27 a) = true := by change decide (27 ≤ 27+a.val) = true; simp
    constructor <;> funext i <;> first | rw [pl] | rw [mi]
    all_goals simp only [tfScale,pc,mc,hr,hh,ite_true,ident,sb,Pi.basisFun_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd]
    all_goals split_ifs <;> first | (exfalso; omega) | (try rw [Fin.ext (show i.val=a.val by omega)]; ring)
    all_goals simp
private lemma mixedRow (M : ChartMatrix) (t : IncTuple 2) : chartAltModel 2 (chartMixed M) (fun i => sb (t.1 i)) = ((tfScale (t.1 0) : ℂ) * (tfScale (t.1 1) : ℂ) / 4) * (pc (t.1 0) * mc (t.1 1) * M (rcReal (t.1 0)) (rcReal (t.1 1)) - pc (t.1 1) * mc (t.1 0) * M (rcReal (t.1 1)) (rcReal (t.1 0))) := by
  rw [chartMixed_eval]; simp only [(splitBasis _).1,(splitBasis _).2,map_smul,LinearMap.smul_apply, Matrix.toBilin'_single,smul_eq_mul]; ring
set_option maxHeartbeats 60000000 in
private lemma symJ : ∀ i j k : Fin 27, rcJEntry i j k = rcJEntry i k j := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 60000000 in
private lemma skewD : ∀ (i : Fin 52) (j k : Fin 27), entry (derivPick i).1 (derivPick i).2 k j = -entry (derivPick i).1 (derivPick i).2 j k := by intro i; fin_cases i <;> decide +kernel
/-- Frozen generators in split coordinates: an integral skew matrix or i times an integral symmetric matrix. -/
theorem chartFrame_mixed (k : TFLabel) : pencilReal (chartFrameForm k) = chartMixed (chartFrameMatrix k) := by
  apply (chartAltModel 2).injective; apply (chartAltCoords 2).injective; funext t
  rw [chartAltCoords_apply,chartAltCoords_apply,chartAltModel_real_apply,mixedRow,tfPrimal_row]
  push_cast
  have hab := t.2 (by decide : (0:Fin 2) < 1)
  cases k with
  | inl i =>
    simp only [chartFrameMatrix,tfEntry,rcInt2,pc,mc]
    rw [skewD i (rcReal (t.1 0)) (rcReal (t.1 1))]; push_cast
    cases rcHalf (t.1 0) <;> cases rcHalf (t.1 1) <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  | inr i =>
    simp only [chartFrameMatrix,tfEntry,pc,mc]
    rw [symJ i (rcReal (t.1 1)) (rcReal (t.1 0))]
    have bad : ¬(rcHalf (t.1 0) = true ∧ rcHalf (t.1 1) = false) := by simp [rcHalf]; omega
    cases h0 : rcHalf (t.1 0) <;> cases h1 : rcHalf (t.1 1)
    all_goals first | exact (bad ⟨h0,h1⟩).elim | (simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring)
end
end E6InstantonComplex
