import Lemmas.QuartFullNextUpper
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Dep
open Sparse
def insertT (q : Nat × ℤ) (t : Std.TreeMap Nat ℤ) := let z := t[q.1]?.getD 0 + q.2; if z = 0 then t.erase q.1 else t.insert q.1 z
def accRow (v : ℤ) (r : Row) (t : Std.TreeMap Nat ℤ) := r.foldr (fun p u => insertT (p.1,v*p.2) u) t
def acc (rs : List Row) : Row → Std.TreeMap Nat ℤ
| [] => ∅
| (i,v)::xs => accRow v (item rs i) (acc rs xs)
lemma insertT_get (p : Nat × ℤ) (t : Std.TreeMap Nat ℤ) (j : Nat) : (insertT p t)[j]?.getD 0 = (if p.1=j then p.2 else 0)+t[j]?.getD 0 := by
  rcases p with ⟨k,v⟩; by_cases h : k=j
  · subst k; simp only [insertT]; split <;> rename_i hh <;> simp_all [add_comm]
  · simp only [insertT]; split <;> simp [Std.TreeMap.getElem?_insert,Std.TreeMap.getElem?_erase,h]
lemma accRow_get (v : ℤ) (r : Row) (t : Std.TreeMap Nat ℤ) (j : Nat) : (accRow v r t)[j]?.getD 0 = v*val r j+t[j]?.getD 0 := by
  induction r with
  | nil => simp [accRow,val]
  | cons p r ih => change (insertT (p.1,v*p.2) (accRow v r t))[j]?.getD 0 = _; rw [insertT_get,ih]; change _ = v*((if p.1=j then p.2 else 0)+val r j)+_; split_ifs <;> ring
open private vadd from Lemmas.SparseReplay
lemma acc_get (rs : List Row) (r : Row) (j : Nat) : (acc rs r)[j]?.getD 0 = val (comb rs r) j := by
  induction r with
  | nil => simp [acc,comb,val]
  | cons p r ih => rw [acc,accRow_get,ih,comb,vadd]
def testFast (rs : List Row) (k : Nat) (r : Row) := match r with
| [] => false
| (i,v)::xs => i == k && v != 0 && xs.all (fun p => p.1 < k) && (acc rs r).isEmpty
lemma zeroFast {rs r} (h : (acc rs r).isEmpty = true) : lin rs r = 0 := by
  rw [← vec_comb]; ext j; change (val (comb rs r) j : ℂ) = 0; rw [← acc_get]
  have he : (acc rs r)[j]? = none := Std.TreeMap.getElem?_of_isEmpty h
  simp [he]
lemma coveredFast {rs : List Row} {k : Nat} {r : Row} (S : Submodule ℂ (Nat → ℂ)) (hs : ∀ j < k, vec (item rs j) ∈ S) (ht : testFast rs k r = true) : vec (item rs k) ∈ S := by
  cases r with
  | nil => contradiction
  | cons p xs =>
    rcases p with ⟨i,v⟩; simp only [testFast,Bool.and_eq_true_iff,beq_iff_eq,bne_iff_ne,List.all_eq_true,decide_eq_true_eq] at ht
    obtain ⟨⟨⟨rfl,hv⟩,hl⟩,hz⟩ := ht
    have he := zeroFast hz; have hx := lin_mem rs xs S (fun q hq => hs q.1 (hl q hq))
    apply (S.smul_mem_iff (by exact_mod_cast hv : (v:ℂ) ≠ 0)).mp
    exact (S.add_mem_iff_left hx).mp (by rw [show (v:ℂ) • vec (item rs i) + lin rs xs = 0 from he]; exact S.zero_mem)
lemma upperFast {rs cs : List Row} {n : Nat} (hn : rs.length ≤ n) (good : ∀ r ∈ cs, testFast rs r.head!.1 r = true) : Module.finrank ℂ (space rs) ≤ (keep cs n).length := by
  let ks := keep cs n
  let f (i : Fin ks.length) := vec (item rs (ks.get i))
  let S := Submodule.span ℂ (Set.range f)
  have allI (i : Nat) (hi : i<n) : vec (item rs i) ∈ S := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hp : i ∈ piv cs
      · obtain ⟨r,hr,he⟩ := List.mem_map.mp hp
        exact coveredFast S (fun j hj => ih j hj (by omega)) (he ▸ good r hr)
      · have hk : i ∈ ks := List.mem_filter.mpr ⟨List.mem_range.mpr hi,by simpa using hp⟩
        obtain ⟨j,hj⟩ := List.mem_iff_get.mp hk; exact Submodule.subset_span ⟨j,congrArg (fun k => vec (item rs k)) hj⟩
  have : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_range f)
  have hle : space rs ≤ S := Submodule.span_le.mpr (by rintro _ ⟨r,hr,rfl⟩; obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hr; simpa [item,List.getElem?_eq_getElem i.isLt] using allI i.val (by omega))
  exact (Submodule.finrank_mono hle).trans (by simpa [S,Set.finrank] using finrank_range_le_card (R:=ℂ) f)
end E8E7Sp1InstantonComplex.Replay.QuartNum.Dep
