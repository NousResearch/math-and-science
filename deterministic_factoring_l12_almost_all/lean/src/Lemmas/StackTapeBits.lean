import Lemmas.StackTapeCore
namespace V7.StackTM
open AlmostAllDetFactorL12
theorem binaryCompat (n : ℕ) : binEncode n = n.bits ∧ binDecode n.bits = n ∧ n.bits.length = n.size := by
  induction n using Nat.binaryRec' with
  | zero => simp [binEncode, Nat.bits,binDecode]
  | bit b n hb ih =>
    have hp := Nat.bit_ne_zero_iff.mpr hb
    have he (m : ℕ) (hm : m≠0) : binEncode m = (m%2==1)::binEncode (m/2) := by cases m <;> simp_all [binEncode]
    rw [he _ hp,Nat.bit_mod_two,Nat.bit_div_two,Nat.bits_append_bit n b hb,Nat.size_bit hp]
    obtain ⟨h₁,h₂,h₃⟩ := ih
    cases b <;> simp [h₁,binDecode,h₂,h₃,Nat.bit_val,Nat.add_comm]
theorem word_at (h : ℤ) (bs : List Bool) (n : ℕ) : word h bs (h+n) = (bs[n]?.map sym).getD .blank := by
  induction bs generalizing h n with
  | nil => simp [word]
  | cons b bs ih =>
    cases n with
    | zero => simp [word]
    | succ n => rw [word, Function.update_of_ne (by omega : h+((n+1:ℕ):ℤ) ≠ h),show h+((n+1:ℕ):ℤ)=h+1+n by omega,ih]; simp
@[simp] theorem word_snoc (h : ℤ) (bs : List Bool) (b : Bool) : Function.update (word h bs) (h+bs.length) (sym b) = word h (bs++[b]) := by
  induction bs generalizing h with
  | nil => simp [word]
  | cons a xs ih =>
    rw [List.cons_append,word,word,List.length_cons,show h+((xs.length+1:ℕ):ℤ)=h+1+xs.length by omega,Function.update_comm (by omega : h ≠ h+1+xs.length),ih]
@[simp] theorem sym_ne (b : Bool) : sym b ≠ .blank := by cases b <;> decide
theorem init_word (n : ℕ) : initTape0 n = word 0 n.bits := by
  rw [← (binaryCompat n).1]; funext z; unfold initTape0
  by_cases hz : 0 ≤ z
  · have zz : z = 0+(z.toNat:ℤ) := by omega
    conv_rhs => rw [zz,word_at]
    by_cases h : z.toNat < (binEncode n).length
    · simp [hz,h,List.getElem?_eq_getElem h]; cases (binEncode n)[z.toNat] <;> rfl
    · simp [hz,h,List.getElem?_eq_none (by omega : (binEncode n).length ≤ z.toNat)]
  · simp [hz,word_below 0 z (binEncode n) (by omega)]
theorem word_read (h : ℕ) (bs : List Bool) (t : ℕ) (ht : bs.length ≤ t) (T : ℤ → TapeSym) (hT : ∀ n : ℕ, T (h+n:ℕ) = (bs[n]?.map sym).getD .blank) : readBitsFrom T h t = bs := by
  induction bs generalizing h t with
  | nil => cases t with
           | zero => rfl
           | succ n => have hz : T (h:ℤ) = .blank := by simpa using hT 0
                       simp [readBitsFrom,hz]
  | cons b bs ih =>
    cases t with
    | zero => simp at ht
    | succ t => have hd : T (h:ℤ) = sym b := by simpa using hT 0
                have hr := ih (h+1) t (by simpa using ht) (fun n => by simpa [Nat.add_assoc,Nat.add_comm 1 n] using hT (n+1))
                cases b <;> simp [readBitsFrom,hd,sym,hr]
end V7.StackTM
