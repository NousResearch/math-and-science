import Lemmas.DelFourDelete
import Lemmas.Grading
namespace F4Sp3Sp1InstantonComplex.DelFour
open C3Sparse ZRows
abbrev D := DeleteRank.DTab
def digit (k s : ℕ) : U := Fin.ofNat 28 (k / s % 32)
def coords (k : ℕ) : Fin 4 → U := ![digit k 32768,digit k 1024,digit k 32,digit k 1]
def wtkey (k : ℕ) := wt (digit k 32768) + wt (digit k 1024) + wt (digit k 32) + wt (digit k 1)
def valid (k : ℕ) : Prop := let u := coords k; u 0 < u 1 ∧ u 1 < u 2 ∧ u 2 < u 3 ∧ pack4 (u 0) (u 1) (u 2) (u 3) = k
instance (k : ℕ) : Decidable (valid k) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))
lemma tupleOf (k : ℕ) (h : valid k) : ∃ t : IncTuple 4,key4 t=k := by
 refine ⟨⟨coords k,Fin.strictMono_iff_lt_succ.mpr (by intro j; fin_cases j; exact h.1; exact h.2.1; exact h.2.2.1)⟩,h.2.2.2⟩
lemma wtkey_key (t : IncTuple 4) : wtkey (key4 t) = ∑ j,wt (t.val j) := by
 have digs (a b c l : U) : digit (pack4 a b c l) 32768 = a ∧ digit (pack4 a b c l) 1024 = b ∧ digit (pack4 a b c l) 32 = c ∧ digit (pack4 a b c l) 1 = l := by simp only [digit,pack4,Fin.ext_iff,Fin.val_ofNat]; omega
 obtain ⟨ha,hb,hc,hl⟩ := digs (t.val 0) (t.val 1) (t.val 2) (t.val 3)
 simp only [wtkey,key4,ha,hb,hc,hl,Fin.sum_univ_four]
def part (d : U) (w : ℤ) (p : Ix) := (deleted d p).filter (fun q => wtkey q.1 == w)
lemma part_mem (d : U) (w : ℤ) (p : Ix) : formOf (part d w p) ∈ C4a.map (erase d) := by
 have hd : (fun t => (zFour p t : ℂ)) ∈ C4a := by rw [z_rows_spec.2]; exact Submodule.subset_span ⟨p,rfl⟩
 have hg := split_grading.2.2.2 _ hd w
 have he : formOf (part d w p) = erase d (fun t => if (∑ j,wt (t.val j))=w then (zFour p t : ℂ) else 0) := by
  funext t; change (val _ _ : ℂ) = if hasI d t then _ else _
  rw [part,filter_val (fun k => wtkey k == w),wtkey_key,deleted,filter_val (miss d),raw_spec]; by_cases h : hasI d t <;> by_cases q : (∑ j, wt (t.val j))=w <;> simp [miss_key,h,q]
 exact he ▸ Submodule.mem_map_of_mem hg
abbrev OK (S : Submodule ℂ (CF 4)) (t : D) := ∀ (k : ℕ) (r : Row ℕ),t[k]? = some r → formOf r ∈ S
lemma norm_val (r : Row ℕ) (a : ℕ) : val (DeleteRank.norm r) a = val r a := by
 unfold DeleteRank.norm; rw [←eval_normalize r a]; generalize normalize r = l
 induction l with
 | nil => rfl
 | cons q l ih => obtain ⟨k,z⟩ := q; by_cases h : z=0 <;> simp [h,valCons,ih]
lemma norm_mem (S : Submodule ℂ (CF 4)) (r : Row ℕ) (h : formOf r ∈ S) : formOf (DeleteRank.norm r) ∈ S := by
 have e : formOf (DeleteRank.norm r) = formOf r := by funext a; exact congrArg (Int.cast : ℤ → ℂ) (norm_val _ _)
 rw [e]; exact h
lemma redOK (S : Submodule ℂ (CF 4)) (t : D) (ht : OK S t) (f : ℕ) (r : Row ℕ) (hr : formOf r ∈ S) : OK S (DeleteRank.red t f r) := by
 induction f generalizing r with
 | zero => exact ht
 | succ f ih =>
  cases r with
  | nil => exact ht
  | cons p r =>
   obtain ⟨k,v⟩ := p; unfold DeleteRank.red; split <;> rename_i h
   · intro j s hs; rw [Std.TreeMap.getElem?_insert] at hs; split at hs
     · cases hs; exact hr
     · exact ht j s hs
   · rename_i q; apply ih; apply norm_mem
     let u := q.head!.2/(Int.gcd q.head!.2 v : ℤ); let b := -(v/(Int.gcd q.head!.2 v : ℤ))
     convert S.add_mem (S.smul_mem (u:ℂ) hr) (S.smul_mem (b:ℂ) (ht k q h)) using 1
     ext a; change ((val _ (key4 a) : ℤ) : ℂ) = _; simp only [valAppend,val_scale',Int.cast_add,Int.cast_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,formOf,u,b]
def tabulate (rs : List (Row ℕ)) : D := rs.foldl (fun t r => DeleteRank.red t 100 (DeleteRank.norm r)) ∅
lemma tabOK (S : Submodule ℂ (CF 4)) (rs : List (Row ℕ)) (hs : ∀ r ∈ rs,formOf r ∈ S) : OK S (tabulate rs) := by
 have loop (l : List (Row ℕ)) (h : ∀ r ∈ l,formOf r ∈ S) (t : D) (ht : OK S t) : OK S (l.foldl (fun t r => DeleteRank.red t 100 (DeleteRank.norm r)) t) := by
  induction l generalizing t with
  | nil => exact ht
  | cons r rs ih => apply ih (fun q hq => h q (by simp [hq])); exact redOK _ _ ht _ _ (norm_mem _ _ (h r (by simp)))
 apply loop _ hs; intro k r h; simp at h
end F4Sp3Sp1InstantonComplex.DelFour
