import Lemmas.CentralAction
namespace E8So16InstantonComplex.Central
open private fastOK from Lemmas.QuarticSparseColumns
abbrev A := Fin 128
def chiZ (c m : A) := symSgn (symParity (BitVec.ofNat 8 (QuarticSparse.fastMask m) &&& BitVec.ofNat 8 c.val))
def dualAdd (c d : A) : A := ⟨c.val ^^^ d.val,Nat.xor_lt_two_pow (n:=7) c.isLt d.isLt⟩
lemma chiZ_mul (c d m) : chiZ c m * chiZ d m = chiZ (dualAdd c d) m := by simp only [chiZ,dualAdd,BitVec.ofNat_xor,← symSign_add]; congr 1; rw [BitVec.and_comm _ (_ ^^^ _),symDist,symParity_add,BitVec.and_comm,BitVec.and_comm (BitVec.ofNat 8 d.val)]
lemma chiZ_add (c m n) : chiZ c (xorIdx m n) = chiZ c m * chiZ c n := by simp only [chiZ,fastOK,xorIdx_mask,BitVec.ofNat_xor,symDist,symParity_add,symSign_add]; ring
set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
private theorem rows : ∀ c : A, (List.ofFn (chiZ c)).sum = (if c=0 then 128 else 0) := by decide +kernel
private theorem cols : ∀ m : A, (List.ofFn (fun c => chiZ c m)).sum = (if m=0 then 128 else 0) := by decide +kernel
abbrev ch (c m : A) : ℂ := chiZ c m
lemma ch_add (c m n) : ch c (xorIdx m n) = ch c m * ch c n := by exact_mod_cast chiZ_add c m n
lemma ch_sum (m : A) : (∑ c, ch c m) = if m=0 then 128 else 0 := by
  have h := cols m; rw [List.sum_ofFn] at h; simpa only [ch,← Int.cast_sum,Int.cast_ite,Int.cast_ofNat,Int.cast_zero] using congrArg (Int.cast : ℤ → ℂ) h
lemma ch_orth (c d : A) : (∑ m, ch c m * ch d m) = if c=d then 128 else 0 := by
  have h := rows (dualAdd c d); rw [List.sum_ofFn] at h
  have eq0 : dualAdd c d = 0 ↔ c=d := by change (⟨_,_⟩ : A) = 0 ↔ _; simp [Fin.ext_iff]
  simp only [eq0] at h; simpa only [ch,← Int.cast_mul,chiZ_mul,← Int.cast_sum,Int.cast_ite,Int.cast_ofNat,Int.cast_zero] using congrArg (Int.cast : ℤ → ℂ) h
end E8So16InstantonComplex.Central
