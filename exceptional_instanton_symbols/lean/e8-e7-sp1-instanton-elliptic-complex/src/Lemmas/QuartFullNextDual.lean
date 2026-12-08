import Lemmas.QuadChartMP
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Dual
open Sparse
def bag (t : Tab) (j : Nat) : Row := t[j]?.getD []
def upd (s : Nat) : Row → Tab → Tab
| [], t => t
| (j,v)::r,t => let u := upd s r t; u.insert j ((s,v)::bag u j)
def tr (s : Nat) : List Row → Tab
| [] => ∅
| r::rs => upd s r (tr (s+1) rs)
lemma upd_val (s k j : Nat) (r : Row) (t : Tab) : val (bag (upd s r t) j) k = (if s=k then val r j else 0) + val (bag t j) k := by
  induction r with
  | nil => simp [upd,val]
  | cons p r ih =>
    rcases p with ⟨a,v⟩
    by_cases h : a=j
    · subst j; simp only [upd,bag,Std.TreeMap.getElem?_insert,compare_eq_iff_eq,ite_true,Option.getD_some] at *
      change (if s=k then v else 0) + val ((upd s r t)[a]?.getD []) k = (if s=k then (if a=a then v else 0)+val r a else 0)+_
      rw [ih]; split_ifs <;> omega
    · have h' : compare a j ≠ .eq := fun e => h (compare_eq_iff_eq.mp e)
      simp only [upd,bag,Std.TreeMap.getElem?_insert,h',ite_false] at *
      change _ = (if s=k then (if a=j then v else 0)+val r j else 0)+_
      simpa [h] using ih
lemma tr_val (s k j : Nat) (rs : List Row) : val (bag (tr s rs) j) k = if k<s then 0 else val (rs[k-s]?.getD []) j := by
  induction rs generalizing s with
  | nil => simp [tr,bag,val]
  | cons r rs ih =>
    rw [tr,upd_val,ih]
    rcases lt_trichotomy k s with hl|he|hg
    · simp [hl,show k<s+1 by omega,show s ≠ k by omega]
    · subst k; simp
    · have e : k-s = (k-(s+1))+1 := by omega
      simp [show ¬ k<s by omega,show ¬ k<s+1 by omega,show s≠k by omega,e]
def dual (rs : List Row) := (((tr 0 rs).toList.map Prod.snd).mergeSort (fun a b => a.length ≤ b.length))
def pad (m : Nat) : (Fin m → ℂ) →ₗ[ℂ] (Nat → ℂ) where
  toFun x j := if h : j < m then x ⟨j,h⟩ else 0
  map_add' x y := by funext j; by_cases h : j < m <;> simp [h]
  map_smul' c x := by funext j; by_cases h : j < m <;> simp [h]
lemma pad_inj (m : Nat) : Function.Injective (pad m) := by
  intro x y he; funext j; simpa [pad] using congrFun he j.val
lemma span_pad {ι : Type} {m : Nat} (f : ι → Fin m → ℂ) : Module.finrank ℂ (Submodule.span ℂ (Set.range (fun i => pad m (f i)))) = Module.finrank ℂ (Submodule.span ℂ (Set.range f)) := by
  change Module.finrank ℂ (Submodule.span ℂ (Set.range ((pad m) ∘ f))) = _
  rw [Set.range_comp, Submodule.span_image]; exact (Submodule.equivMapOfInjective _ (pad_inj m) _).finrank_eq.symm
lemma entries (rs : List Row) (j k : Nat) : vec (bag (tr 0 rs) j) k = vec (rs[k]?.getD []) j := by simp [vec,tr_val]
lemma mem_dual (rs : List Row) (r : Row) : r ∈ dual rs ↔ ∃ j : Nat, (tr 0 rs)[j]? = some r := by
  rw [dual,(List.mergeSort_perm _ _).mem_iff,List.mem_map]; constructor
  · rintro ⟨⟨j,q⟩,hq,rfl⟩; exact ⟨j,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hq⟩
  · rintro ⟨j,h⟩; exact ⟨(j,r),Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h,rfl⟩
theorem dual_dim (rs : List Row) : Module.finrank ℂ (space rs) = Module.finrank ℂ (space (dual rs)) := by
  let t := tr 0 rs
  let m := (t.toList.map Prod.fst).sum+1
  have bound {j : Nat} {r : Row} (h : t[j]? = some r) : j < m := by
    have hh := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h
    have hj : j ∈ t.toList.map Prod.fst := List.mem_map.mpr ⟨(j,r),hh,rfl⟩
    exact Nat.lt_succ_of_le (List.le_sum_of_mem hj)
  let A : Matrix (Fin rs.length) (Fin m) ℂ := fun i j => vec (rs.get i) j.val
  have col (j : Fin m) : vec (bag t j.val) = pad rs.length (A.col j) := by
    ext k; rw [entries]; by_cases hk : k<rs.length
    · simp [pad,hk,A,Matrix.col]; rfl
    · simp [pad,hk,vec,val]
  have row (i : Fin rs.length) : vec (rs.get i) = pad m (A.row i) := by
    ext j; by_cases hj : j < m
    · simp [pad,hj,A,Matrix.row]
    · have hn : t[j]? = none := by cases h : t[j]? with | none => rfl | some r => exact False.elim (hj (bound h))
      have hh := entries rs j i.val
      simpa [bag,show (tr 0 rs)[j]? = none from hn,pad,hj,vec,val,List.getElem?_eq_getElem i.isLt] using hh.symm
  have hr : space rs = Submodule.span ℂ (Set.range fun i => pad m (A.row i)) := by
    unfold space; congr 1; ext v; constructor
    · rintro ⟨r,hr,rfl⟩; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr; exact ⟨i,(row i).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨rs.get i,rs.get_mem i,row i⟩
  have hc : space (dual rs) = Submodule.span ℂ (Set.range fun j => pad rs.length (A.col j)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr; rintro _ ⟨r,hr',rfl⟩; obtain ⟨j,hj⟩ := (mem_dual rs r).mp hr'; apply Submodule.subset_span
      exact ⟨⟨j,bound hj⟩,by simpa [bag,show t[j]? = some r from hj] using (col ⟨j,bound hj⟩).symm⟩
    · apply Submodule.span_le.mpr; rintro _ ⟨j,rfl⟩; change pad rs.length (A.col j) ∈ space (dual rs); rw [← col]; cases h : t[j.val]? with
      | none => simpa [bag,h,vec,val] using (space (dual rs)).zero_mem
      | some r => apply Submodule.subset_span; exact ⟨r,(mem_dual rs r).mpr ⟨j.val,h⟩,by simp [bag,h]⟩
  rw [hr,hc,span_pad,span_pad,← A.rank_eq_finrank_span_row,← A.rank_eq_finrank_span_cols]
end E8E7Sp1InstantonComplex.Replay.QuartNum.Dual
