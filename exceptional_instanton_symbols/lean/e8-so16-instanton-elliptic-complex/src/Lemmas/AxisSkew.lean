import Lemmas.AxisCharacter
namespace E8So16InstantonComplex
private lemma jump_data : ∀ g : Fin 120, BitVec.ofNat 8 (symJump g) &&& symOcc g = 0 ∧ symParity (BitVec.ofNat 8 (symJump g) &&& symPhase g) = true := by decide +kernel
private lemma negchar (g : Fin 120) (s : SymByte) : symCharacter g (s ^^^ BitVec.ofNat 8 (symJump g)) = - symCharacter g s := by
  have ⟨ho,hp⟩ := jump_data g
  have ez (x : SymByte) : x ^^^ 0 = x := by simp
  simp only [symCharacter,symDist,symParity_add,ho,hp,ez]
  split_ifs
  · cases symConst g <;> cases symParity (s &&& symPhase g) <;> rfl
  · simp
lemma symEntry_skew (g : Fin 120) (i j : Fin 128) : symEntry g (splitMask i) (splitMask j) = -symEntry g (splitMask j) (splitMask i) := by
  rw [symCharacter_entry,symCharacter_entry]
  have hh : splitMask i = symRow g (splitMask j) ↔ splitMask j = symRow g (splitMask i) := by
    unfold symRow; constructor <;> intro h <;> rw [h,Nat.xor_xor_cancel_right]
  simp only [hh]; split_ifs with h
  · rw [h,symRow,BitVec.ofNat_xor,negchar]
  · simp
end E8So16InstantonComplex
