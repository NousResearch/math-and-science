import Lemmas.SplitDefs
namespace E7Su8InstantonComplex
private def AxisCol (g : Fin 63) (j : Fin 70) : List ℕ × ℤ :=
  let s := sList j
  if g.val < 7 then (s,(if s.contains g.val then 1 else 0) - (if s.contains 7 then 1 else 0))
  else (replaceElem (rootPair g).1 (rootPair g).2 s).getD (s,0)
private def AxisMaskIx (s : List ℕ) : Fin 70 :=
  let I := if s.contains 0 then s else compList s
  let b := I.getD 1 1; let c := I.getD 2 2; let d := I.getD 3 3
  Fin.ofNat 70 ((if s.contains 0 then 0 else 35) + (35 - Nat.choose (8-b) 3) + (Nat.choose (7-b) 2 - Nat.choose (8-c) 2) + (d-c-1))
def AxisDest (g : Fin 63) (j : Fin 70) : Fin 70 := AxisMaskIx (compList (AxisCol g j).1)
def AxisCoeff (g : Fin 63) (j : Fin 70) : ℤ := let t := sList (AxisDest g j); wedge4Sign t (compList t) * (AxisCol g j).2
private theorem AxisColCorrect (g : Fin 63) (i j : Fin 70) : splitEntry g i j = wedge4Sign (sList i) (compList (sList i)) * (if (AxisCol g j).1 = compList (sList i) then (AxisCol g j).2 else 0) := by
  by_cases hg : g.val < 7
  · simp [splitEntry,AxisCol,hg,eq_comm]
  · cases h : replaceElem (rootPair g).1 (rootPair g).2 (sList j) with
    | none => simp [splitEntry,AxisCol,hg,h]
    | some v => obtain ⟨s,w⟩ := v; simp [splitEntry,AxisCol,hg,h]
private theorem AxisCInj : ∀ i j : Fin 70, compList (sList i) = compList (sList j) → i=j := by decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem AxisDestCorrect : ∀ (g : Fin 63) (j : Fin 70), compList (sList (AxisDest g j)) = (AxisCol g j).1 := by decide +kernel
theorem AxisEntry (g : Fin 63) (i j : Fin 70) : splitEntry g i j = if i = AxisDest g j then AxisCoeff g j else 0 := by
  rw [AxisColCorrect,←AxisDestCorrect]; by_cases h : i = AxisDest g j
  · subst i; simp [AxisCoeff]
  · have hh : compList (sList (AxisDest g j)) ≠ compList (sList i) := fun H => h (AxisCInj _ _ H).symm
    simp [h,hh]
end E7Su8InstantonComplex
