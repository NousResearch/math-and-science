import Lemmas.CubicCharacter
namespace Spin10InstantonComplex
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
noncomputable def cNorm (h : CSlot) (g : CGen) : Form 3 := (cS g h : ℝ) • realThreeCol (h ^^^ cD g,g)
def cTerm (h : CSlot) (g : CGen) (x y z : CSlot) : ℤ := if x = h ^^^ cD g then cS g h * cEnt g y z else 0
def cVal (h : CSlot) (g : CGen) (x y z : CSlot) : ℤ := cTerm h g x y z - cTerm h g y x z + cTerm h g z x y
theorem cNorm_eval (h : CSlot) (g : CGen) (t : IncTuple 3) : cNorm h g t = (cVal h g (t.val 0) (t.val 1) (t.val 2) : ℝ) := by
  have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  have h10 : (1 : Fin 3).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have h20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  simp [cNorm,cVal,cTerm,realThreeCol,wedge1,Fin.sum_univ_three,PiLp.single_apply,cubicEntry_xor,h21,h10,h11,h20,ite_mul,mul_ite,mul_add,sub_eq_add_neg,apply_ite Neg.neg]
def cMask (g : CGen) : CSlot := ⟨((if cS g 1 = cS g 0 then 0 else 1) + (if cS g 2 = cS g 0 then 0 else 2) + (if cS g 4 = cS g 0 then 0 else 4) + (if cS g 8 = cS g 0 then 0 else 8) + (if cS g 16 = cS g 0 then 0 else 16)) % 32, Nat.mod_lt _ (by decide)⟩
def cChi (m x : CSlot) : ℤ := if popcount5 (m.val &&& x.val) % 2 = 0 then 1 else -1
theorem cS_mask : ∀ (g : CGen) (c : CSlot), cS g c = cS g 0 * cChi (cMask g) c := by decide +kernel
theorem cChi_mul (m x y : CSlot) : cChi m x * cChi m y = cChi m (x ^^^ y) := by fin_cases m <;> decide +revert +kernel
theorem cChar (g : CGen) (h c : CSlot) : cS g h * cS g c = cS g 0 * cS g (c ^^^ h) := by
  rw [cS_mask g h,cS_mask g c,cS_mask g (c ^^^ h),← cChi_mul]; ring
theorem cXv (a b : CSlot) : (a ^^^ b).val = (a.val ^^^ b.val) := (Fin.xor_val a b).trans (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n:=5) a.isLt b.isLt))
private theorem xorPack (x y d h : CSlot) : (x = h ^^^ d ↔ x ^^^ h = (0:CSlot) ^^^ d) ∧ (x = y ^^^ d ↔ x ^^^ h = (y ^^^ h) ^^^ d) := by
  simp only [Fin.ext_iff,cXv,Fin.val_zero,Nat.zero_xor]
  constructor <;> constructor <;> intro H
  · rw [H]; simp [Nat.xor_comm]
  · have K := congrArg (· ^^^ h.val) H; simpa [Nat.xor_comm d.val h.val] using K
  · rw [H]; ac_rfl
  · rw [Nat.xor_right_comm] at H; exact Nat.xor_left_inj.mp H
theorem cTerm_translate (h : CSlot) (g : CGen) (x y z : CSlot) : cTerm h g x y z = cTerm 0 g (x ^^^ h) (y ^^^ h) (z ^^^ h) := by
  simp only [cTerm,cEnt,← (xorPack x z (cD g) h).1,← (xorPack y z (cD g) h).2,mul_ite,mul_zero,cChar g h z]
theorem cVal_translate (h : CSlot) (g : CGen) (x y z : CSlot) : cVal h g x y z = cVal 0 g (x ^^^ h) (y ^^^ h) (z ^^^ h) := by unfold cVal; rw [cTerm_translate h g x y z,cTerm_translate h g y x z,cTerm_translate h g z x y]
theorem cVal_off (g : CGen) (x y z : CSlot) (hn : z ≠ x ^^^ y) : cVal 0 g x y z = 0 := by
  have H (d : CSlot) : (x = (0:CSlot) ^^^ d → y ≠ z ^^^ d) ∧ (y = 0 ^^^ d → x ≠ z ^^^ d) ∧ (z = 0 ^^^ d → x ≠ y ^^^ d) := by
    simp only [ne_eq,Fin.ext_iff,cXv,Fin.val_zero,Nat.zero_xor] at *
    refine ⟨?_,?_,?_⟩ <;> intro A B <;> apply hn <;> rw [A,B] <;> simp
  have T (a b c : CSlot) (ht : a = 0 ^^^ cD g → b ≠ c ^^^ cD g) : cTerm 0 g a b c = 0 := by
    by_cases ha : a = 0 ^^^ cD g
    · simp [cTerm,cEnt,ha,ht ha]
    · simp [cTerm,ha]
  obtain ⟨h1,h2,h3⟩ := H (cD g)
  simp [cVal,T _ _ _ h1,T _ _ _ h2,T _ _ _ h3]
end Spin10InstantonComplex
