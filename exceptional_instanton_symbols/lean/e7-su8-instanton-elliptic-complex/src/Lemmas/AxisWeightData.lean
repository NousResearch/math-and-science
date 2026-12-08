import Lemmas.SplitDefs
namespace E7Su8InstantonComplex
private def AxisMask (s : List ℕ) : ℤ := (s.map (fun a => (2 : ℤ)^a)).sum
private theorem AxisCompl : ∀ i : Fin 70, wt i + AxisMask (compList (sList i)) = 255 := by decide +kernel
private theorem AxisInj : Function.Injective wt := by change ∀ i j : Fin 70, wt i = wt j → i=j; decide +kernel
private def AxisRepCheck (g : Fin 63) (j : Fin 70) : Bool := match replaceElem (rootPair g).1 (rootPair g).2 (sList j) with | none => true | some (s,_) => decide (AxisMask s = wt j + 2^(rootPair g).1 - 2^(rootPair g).2)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem AxisRepl : ∀ (g : Fin 63) (j : Fin 70), AxisRepCheck g j = true := by decide +kernel
private def AxisGW (g : Fin 63) : ℤ := if g.val < 7 then 255 else 255 - 2^(rootPair g).1 + 2^(rootPair g).2
private theorem AxisSupport (g : Fin 63) (i j : Fin 70) : splitEntry g i j = 0 ∨ wt i + wt j = AxisGW g := by
  have hc := AxisCompl i
  have hr := AxisRepl g j
  simp only [AxisRepCheck] at hr
  by_cases hg : g.val < 7
  · by_cases h : compList (sList i) = sList j
    · right; rw [h] at hc; simpa [AxisGW,hg,AxisMask,wt] using hc
    · left; simp [splitEntry,hg,h]
  · cases he : replaceElem (rootPair g).1 (rootPair g).2 (sList j) with
    | none => left; simp [splitEntry,hg,he]
    | some v =>
      obtain ⟨s,n⟩ := v
      by_cases h : s = compList (sList i)
      · right; subst s; rw [he] at hr; simp only [decide_eq_true_eq] at hr; simp only [AxisGW,ite_eq_right hg]; omega
      · left; simp [splitEntry,hg,he,h]
theorem AxisWeightData : Function.Injective wt ∧ ∀ g, ∃ d : ℤ, ∀ i j, splitEntry g i j = 0 ∨ wt i + wt j = d := ⟨AxisInj,fun g => ⟨_,AxisSupport g⟩⟩
end E7Su8InstantonComplex
