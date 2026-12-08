import Lemmas.FourSyzygyTable
namespace F4Sp3Sp1InstantonComplex.FourSyz
open C3Sparse ZRows
abbrev ZMap := Std.TreeMap ℕ ℤ
def addZ (p : ℕ×ℤ) (m : ZMap) := m.insert p.1 (p.2 + m.getD p.1 0)
def accum (r : R) : ZMap := r.foldr addZ ∅
def zeroR (r : R) := (accum r).toList.all fun p => p.2 == 0
lemma acc_eval (r : R) (a : ℕ) : (accum r).getD a 0 = val r a := by
 induction r with
 | nil => simp [accum,val]
 | cons p l ih => rcases p with ⟨k,v⟩; change ((accum l).insert k (v+(accum l).getD k 0)).getD a 0 = _; simp only [Std.TreeMap.getD_insert,valCons,Nat.compare_eq_eq]; by_cases h : k=a <;> simp [h,ih]
lemma zeroR_sound (r : R) (h : zeroR r) (a : ℕ) : val r a = 0 := by
 rw [←acc_eval]; cases e : (accum r)[a]? with
 | none => simp [Std.TreeMap.getD_eq_getD_getElem?,e]
 | some z => have H := List.all_eq_true.mp h (a,z) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr e); simpa [Std.TreeMap.getD_eq_getD_getElem?,e] using (beq_iff_eq.mp H)
noncomputable def test (n : ℕ) : Bool := let x := T.atN n; if x=0 then true else match unpackR 256 x with | [] => false | (k,d)::r => decide (k=n ∧ d≠0) && r.all (fun a => decide (a.1<n)) && zeroR (combine vw ((k,d)::r))
noncomputable def S := Submodule.span ℂ (Set.range (fun j : Fin free.length => fw (free.get j)))
private lemma sum_mem (r : R) (h : ∀ a ∈ r, fw a.1∈S) : (fun t => ((r.map fun q => (q.2:ℂ)*fw q.1 t).sum)) ∈ S := by
 induction r with
 | nil => exact S.zero_mem
 | cons q r ih => exact S.add_mem (S.smul_mem (q.2:ℂ) (h q (by simp))) (ih (fun a ha => h a (by simp [ha])))
private lemma cast_sum (r : R) (t : IncTuple 4) : ((val (combine vw r) (key4 (t.val 0) (t.val 1) (t.val 2) (t.val 3)) : ℤ) : ℂ) = (r.map (fun p => (p.2:ℂ)*fw p.1 t)).sum := by rw [val_combine',Int.cast_list_sum,List.map_map]; simp [Function.comp_def,fw]
lemma step_mem (n : ℕ) (hn : n<9072) (ht : test n) (ih : ∀ k<n,fw k ∈ S) : fw n ∈ S := by
 by_cases hx : T.atN n = 0
 · have e : n∈free := List.mem_filter.mpr ⟨List.mem_range.mpr hn,beq_iff_eq.mpr hx⟩
   obtain ⟨j,hj⟩ := List.mem_iff_get.mp e; apply Submodule.subset_span; exact ⟨j,congrArg fw hj⟩
 · unfold test at ht; simp only [hx,ite_false] at ht; cases he : unpackR 256 (T.atN n) with
   | nil => simp [he] at ht
   | cons q r =>
     rcases q with ⟨k,d⟩; simp only [he,Bool.and_eq_true_iff,decide_eq_true_eq] at ht
     obtain ⟨⟨⟨rfl,hd⟩,hl⟩,hz⟩ := ht
     have hm := sum_mem r (fun a ha => ih a.1 (of_decide_eq_true (List.all_eq_true.mp hl a ha)))
     apply (S.smul_mem_iff (show (d:ℂ)≠0 by exact_mod_cast hd)).mp
     convert S.neg_mem hm using 1; funext t
     have H := cast_sum ((k,d)::r) t; rw [zeroR_sound _ hz,Int.cast_zero] at H
     rw [List.map_cons,List.sum_cons] at H
     exact eq_neg_of_add_eq_zero_left H.symm
theorem replay_upper (h : ∀ n : Fin 9072,test n.val) : Module.finrank ℂ C4a ≤ 8036 := by
 have H : ∀ n, n<9072 → fw n ∈ S := by intro n; induction n using Nat.strong_induction_on with | h n ih => intro hn; exact step_mem n hn (h ⟨n,hn⟩) (fun k hk => ih k hk (by omega))
 exact (Submodule.finrank_mono (all_mem H)).trans ((finrank_range_le_card (R:=ℂ) (fun j : Fin free.length => fw (free.get j))).trans (by rw [Fintype.card_fin,free_len]))
end F4Sp3Sp1InstantonComplex.FourSyz
