import Lemmas.TrBridge
import Lemmas.TrPullEntry
import Lemmas.TrMix
namespace E6Sp4InstantonComplex
noncomputable section
def trNum (g : Fin 36) (i j : Fin 42) := trSA g * trBlock (trA g) i j + trSB g * trBlock (trB g) i j
def trN (g : Fin 36) (i j : Fin 42) := trGExp g + trExp i + trExp j
def trCheck (g : Fin 36) (i j : Fin 42) : Bool := if i < j then
  let r := sp4RawInt g i j; let v := trNum g i j
  if trN g i j=0 then r == v else if trN g i j=2 then r == -v else r == 0 && v == 0
  else true
private theorem num_ok {g i j} (h : trCheck g i j = true) (ij : i < j) : (sp4RawInt g i j : ℂ) = Complex.I^(trN g i j)*(trNum g i j : ℂ) := by
  simp only [trCheck,ite_eq_left ij] at h
  split at h
  · rename_i hn; simp [hn,beq_iff_eq.mp h]
  · split at h
    · rename_i hn; simp [hn,beq_iff_eq.mp h,Complex.I_sq]
    · simp only [Bool.and_eq_true,beq_iff_eq] at h; simp [h.1,h.2]
def trP (g : Fin 36) := trPull trE 2 (splitForm g)
theorem trFormOfCheck (hc : ∀ g i j, trCheck g i j = true) (g : Fin 36) : trCast (sp4Form g) = Complex.I^(trGExp g) • trMix trP g := by
  funext t
  let i := t.val 0; let j := t.val 1
  have hij : i < j := t.property (by decide : (0 : Fin 2) < 1)
  change (((sp4RawInt g i j : ℝ) / (basisDenom i * basisDenom j) : ℝ) : ℂ) = _
  push_cast
  change (sp4RawInt g i j : ℂ) / _ = Complex.I^trGExp g * ((trSA g : ℂ) * trPull trE 2 (splitForm (trA g)) t + (trSB g : ℂ) * trPull trE 2 (splitForm (trB g)) t)
  rw [num_ok (hc g i j) hij,trPullEntry,trPullEntry]
  simp only [trN,pow_add,trNum,Int.cast_add,Int.cast_mul,trCoef,div_eq_mul_inv,mul_inv_rev]
  dsimp only [i,j]; ring
theorem trBaseOfCheck (hc : ∀ g i j, trCheck g i j = true) : C2a.map (trPull trE 2).toLinearMap = trComplexify sp4Subspace := by
  rw [C2a,Submodule.map_span,←Set.range_comp,sp4Subspace,trComplexify_span,←Set.range_comp]
  change Submodule.span ℂ (Set.range trP) = Submodule.span ℂ (Set.range (fun g => trCast (sp4Form g)))
  rw [←trMixSpan trP]
  have he (T : Submodule ℂ (CF 2)) : (Submodule.span ℂ (Set.range (trMix trP)) ≤ T) ↔ (Submodule.span ℂ (Set.range (fun g => trCast (sp4Form g))) ≤ T) := by
    simp only [Submodule.span_le,Set.range_subset_iff,SetLike.mem_coe,trFormOfCheck hc,Submodule.smul_mem_iff _ (pow_ne_zero _ Complex.I_ne_zero)]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
end
end E6Sp4InstantonComplex
