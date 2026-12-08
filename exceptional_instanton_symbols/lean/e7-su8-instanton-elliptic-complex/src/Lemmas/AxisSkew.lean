import Lemmas.AxisFast
namespace E7Su8InstantonComplex
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
private abbrev AxisD (g : Fin 63) (j : Fin 70) := (AxisFast g j).1
private abbrev AxisC (g : Fin 63) (j : Fin 70) := (AxisFast g j).2
private lemma AxisSkCol : ∀ (g : Fin 63) (j : Fin 70), AxisC g j ≠ 0 → AxisD g (AxisD g j) = j ∧ AxisC g (AxisD g j) = -AxisC g j := by decide +kernel
private lemma AxisQuick (g : Fin 63) (i j : Fin 70) : splitEntry g i j = if i = AxisD g j then AxisC g j else 0 := by
  rw [AxisEntry]; simp only [AxisD,AxisC,←AxisFastOK]
theorem AxisSkew (g : Fin 63) (i j : Fin 70) : splitEntry g i j = -splitEntry g j i := by
  rw [AxisQuick,AxisQuick]; split_ifs with a b b
  · by_cases h : AxisC g j = 0
    · by_cases k : AxisC g i = 0
      · omega
      · have hk := (AxisSkCol g i k).2; rw [←b] at hk; omega
    · have hk := (AxisSkCol g j h).2; rw [←a] at hk; omega
  · have h : AxisC g j = 0 := by
      by_contra hh; have hk := (AxisSkCol g j hh).1; rw [←a] at hk; exact b hk.symm
    omega
  · have h : AxisC g i = 0 := by
      by_contra hh; have hk := (AxisSkCol g i hh).1; rw [←b] at hk; exact a hk.symm
    omega
  · simp
end E7Su8InstantonComplex
