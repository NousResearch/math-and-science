import Lemmas.AxisCert01
import Lemmas.AxisCert23
import Lemmas.AxisCert45
namespace E7Spin12Sp1InstantonComplex
open AxisTable
private theorem transCol (q : Fin 6) : cert q := by
  fin_cases q <;> first | exact c01.1 | exact c01.2 | exact c23.1 | exact c23.2 | exact c45.1 | exact c45.2
theorem axis_translate (q : Fin 6) : ∃ (p : Equiv.Perm (Fin 64)), (∀ i, p i = i ^^^ (Fin.ofNat 64 (2^(q.val)))) ∧ ∀ g : Fin 69, ∃ (h : Fin 69) (s : ℤ), ∀ i j, splitEntry g (p i) (p j) = s * splitEntry h i j := by
  refine ⟨perm q,fun _ => rfl,fun g => ⟨gen q g,sign q g,?_⟩⟩
  intro i j
  obtain ⟨hd,hc⟩ := transCol q g j
  simp only [entry]
  change (if flip q i = destIx g (flip q j) then coeff g (flip q j) else 0) = _
  rw [hd,hc]
  change (if perm q i = perm q (destIx (gen q g) j) then _ else _) = _
  simp only [Equiv.apply_eq_iff_eq,mul_ite,mul_zero]
end E7Spin12Sp1InstantonComplex
