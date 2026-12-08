import Lemmas.DeletedXorCert
import Lemmas.ChangeIdeal
namespace Spin10InstantonComplex
noncomputable section

def delSign (m x : Bool) : ℤ := if m && x then -1 else 1
set_option maxHeartbeats 10000000 in
theorem delChar_prod : ∀ (m c : Fin 32), delChar m c = ∏ p : Fin 5, delSign (m.val.testBit p.val) (c.val.testBit p.val) := by decide
theorem delXor_val (s t : Fin 32) : (s ^^^ t).val = (s.val ^^^ t.val) := by rw [Fin.xor_val,Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n:=5) s.isLt t.isLt)]
theorem delChar_xor (m a c : Fin 32) : delChar m (c ^^^ a) = delChar m a * delChar m c := by
  simp only [delChar_prod,delXor_val,Nat.testBit_xor,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro p _
  cases m.val.testBit p.val <;> cases a.val.testBit p.val <;> cases c.val.testBit p.val <;> decide
theorem delXor_invol : ∀ (a c : Fin 32), (c ^^^ a) ^^^ a = c := by decide
theorem delXor_zero : ∀ a : Fin 32, (0 ^^^ a) = a := by decide
theorem delXor_swapLast (x a b : Fin 32) : (x ^^^ a) ^^^ b = (x ^^^ b) ^^^ a := by
  apply Fin.ext; simp only [delXor_val,Nat.xor_assoc]; rw [Nat.xor_comm a.val b.val]
theorem delEntry_xor (g : SG) (a r c : Fin 32) : delEntry g (r ^^^ a) (c ^^^ a) = delChar (delProfile g) a * delEntry g r c := by
  have hm : delMate g (c ^^^ a) = delMate g c ^^^ a := by rw [(delXor_profile _ _).1,delXor_swapLast,(delXor_profile g c).1]
  have he : (r ^^^ a) = (delMate g c ^^^ a) ↔ r = delMate g c := (Function.LeftInverse.injective (f:=fun i => i ^^^ a) (g:=fun i => i ^^^ a) (delXor_invol a)).eq_iff
  simp only [delEntry,hm,he]; split_ifs
  · rw [(delXor_profile g (c ^^^ a)).2,delChar_xor,(delXor_profile g c).2,mul_assoc]
  · simp

theorem delEntry_skew (g : SG) (r c : Fin 32) : delEntry g c r = -delEntry g r c := by
  have h : c = delMate g r ↔ r = delMate g c := by
    constructor <;> intro H <;> subst_vars <;> simp only [(delMate_props _ _).1]
  simp only [delEntry,h]; split_ifs with h'
  · subst r; exact (delMate_props g c).2.1
  · simp

theorem delEntry_base (g : SG) (t : IncTuple 2) : (delEntry g (t.val 0) (t.val 1) : ℂ) = splitColumn g t := by
  let r := t.val 0; let c := t.val 1
  have hrc : r < c := t.property (by decide : (0 : Fin 2) < 1)
  change (delEntry g r c : ℂ) = _
  by_cases hc : c.val < 16
  · have hm := (delMate_props g c).2.2.2.2 hc
    have H : r ≠ delMate g c := by intro e; have := congrArg Fin.val e; omega
    simp only [delEntry,if_neg H,Int.cast_zero]
    cases g with
    | none => change 0 = if c.val = r.val+16 then 1 else 0; rw [if_neg (by omega)]
    | some p => rw [show splitColumn (some p) t = splitCol _ _ t from rfl,splitCol_word]; change 0 = if r.val < 16 ∧ 16 ≤ c.val ∧ _ then _ else _; rw [if_neg (by omega)]
  · simp only [delEntry,delMate,delCoef,if_neg hc,apply_ite (fun x : ℤ => (x : ℂ)),Int.cast_zero]
    cases g with
    | none =>
      change (if r = (⟨c.val%16, by omega⟩ : Fin 32) then ((1:ℤ):ℂ) else 0) = if c.val = r.val+16 then 1 else 0
      have H : r = (⟨c.val%16, by omega⟩ : Fin 32) ↔ c.val = r.val+16 := by rw [Fin.ext_iff]; change r.val = c.val%16 ↔ _; omega
      simp only [H,Int.cast_one]
    | some p =>
      rw [show splitColumn (some p) t = splitCol _ _ t from rfl,splitCol_word]
      change (if r = (gammaWord p.val.1 p.val.2 c).1 then ((gammaWord p.val.1 p.val.2 c).2 : ℂ) else 0) = if r.val < 16 ∧ 16 ≤ c.val ∧ r = (gammaWord p.val.1 p.val.2 c).1 then _ else _
      have H : (gammaWord p.val.1 p.val.2 c).1.val < 16 := (delMate_props (some p) c).2.2.2.1
      split_ifs <;> simp_all <;> rfl

def delPair (r c : Fin 32) (h : r < c) : IncTuple 2 := ⟨![r,c],Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact h)⟩
theorem delAlt_entry (g : SG) (r c : Fin 32) : tupleAlt 2 (splitColumn g) ![axis r,axis c] = (delEntry g r c : ℂ) := by
  have hlt (u v : Fin 32) (h : u < v) : tupleAlt 2 (splitColumn g) ![axis u,axis v] = (delEntry g u v : ℂ) := by
    let t := delPair u v h
    have e : ![axis u,axis v] = (fun j => axis (t.val j)) := by funext j; fin_cases j <;> rfl
    rw [e,tupleAlt_eval]; exact (delEntry_base g t).symm
  rcases lt_trichotomy r c with h|rfl|h
  · exact hlt _ _ h
  · rw [(tupleAlt 2 (splitColumn g)).map_eq_zero_of_eq _ (i:=0) (j:=1) rfl (by decide)]
    simp [delEntry,Ne.symm (delMate_props g r).2.2.1]
  · have e : ![axis r,axis c] = ![axis c,axis r] ∘ Equiv.swap (0 : Fin 2) 1 := by funext j; fin_cases j <;> simp
    rw [e,AlternatingMap.map_swap _ _ (by decide),hlt _ _ h,delEntry_skew g c r,Int.cast_neg]
end
end Spin10InstantonComplex
