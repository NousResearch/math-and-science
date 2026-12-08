import Lemmas.AxisFast
namespace E7Su8InstantonComplex
private abbrev AxisD (g : Fin 63) (j : Fin 70) := (AxisFast g j).1
private abbrev AxisC (g : Fin 63) (j : Fin 70) := (AxisFast g j).2
private def AxisSF (q : Bool) (i : Fin 70) : ℤ := if (if q then 1174334760936292352 else 171002039043315864712 : ℕ).testBit i.val then -1 else 1
private theorem AxisSFOK : ∀ (q : Bool) (i : Fin 70), AxisSF q i = AxisSign q i := by decide +kernel
def AxisTestB (q : Bool) (g : Fin 63) (j : Fin 70) : Bool :=
  let h := AxisGen q g; let d := AxisD h j
  ((AxisD g (AxisMove q j)) == AxisMove q d) && ((AxisB q g == 0) || ((AxisD 6 j) == d)) && (AxisSF q d * AxisSF q j * AxisC g (AxisMove q j) == AxisA q g * AxisC h j + AxisB q g * AxisC 6 j)
private theorem AxisQuick (g : Fin 63) (i j : Fin 70) : splitEntry g i j = if i = AxisD g j then AxisC g j else 0 := by rw [AxisEntry]; simp only [AxisD,AxisC,←AxisFastOK]
theorem AxisTestSound (q : Bool) (g : Fin 63) (i j : Fin 70) (H : AxisTestB q g j = true) : AxisSign q i * AxisSign q j * splitEntry g (AxisMove q i) (AxisMove q j) = AxisA q g * splitEntry (AxisGen q g) i j + AxisB q g * splitEntry 6 i j := by
  simp only [AxisTestB,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,AxisSFOK] at H
  obtain ⟨⟨hd,hb⟩,hc⟩ := H
  simp only [AxisQuick,hd,(AxisMoveInj q).eq_iff]
  by_cases b : AxisB q g = 0
  · simp only [b,zero_mul,add_zero] at hc ⊢; split_ifs with h
    · subst i; exact hc
    · simp
  · rw [hb.resolve_left b]; split_ifs with h
    · subst i; exact hc
    · simp
end E7Su8InstantonComplex
