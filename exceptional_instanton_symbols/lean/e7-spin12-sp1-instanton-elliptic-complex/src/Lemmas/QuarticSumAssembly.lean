import Lemmas.QuarticSumEnum
import Lemmas.QuarticSumTables
namespace E7Spin12Sp1InstantonComplex.QuarticSumBits
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
def table (d : Bool) := if d then delTable else fullTable
def tree (d : Bool) := Std.TreeMap.ofList (table d)
def score (d : Bool) (k : List ℤ) := ((tree d)[k]?).getD 1000000
private theorem treeList (d : Bool) : (tree d).toList = table d := by cases d <;> decide +kernel
private theorem score_sound (d : Bool) (k : List ℤ) (h : score d k < 1000000) : (k,score d k) ∈ table d := by
  rw [←treeList, Std.TreeMap.mem_toList_iff_getElem?_eq_some]; unfold score at *; cases e : (tree d)[k]? with
  | none => simp [e] at h
  | some v => simp
-- A missing key contributes a sentinel larger than the entire certified sum.
def val (d : Bool) (i : ℕ) := score d (qcListKey d (word i))
attribute [local irreducible] qcWeights qcKeys indices orbitTotal qBlock
theorem assemble (d : Bool) (N : ℕ) (hn : N < 1000000) (h : (indices.map (val d)).sum = N) (hr : ∀ p ∈ table d, qcRepRank d p.1 = p.2) : orbitTotal d = N := by
  let r := fun x => score d (qcListKey d x)
  have hs : (qcWeights.map r).sum = N := by
    rw [←(words_perm.map r).sum_eq, List.map_map]; exact h
  refine (qc_table_total d (score d) ?_).trans hs
  intro k hk
  have hm : ∃ x ∈ qcWeights, qcListKey d x = k := by simpa only [qcKeys,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_map] using hk
  obtain ⟨x,hx,rfl⟩ := hm
  have hle : r x ≤ (qcWeights.map r).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨x,hx,rfl⟩)
  exact hr _ (score_sound d _ (lt_of_le_of_lt hle (hs ▸ hn)))
def sectionSum (d : Bool) (start len : ℕ) := (((List.range' start len).filter support.testBit).map (val d)).sum
theorem split_section (d : Bool) (a b c : ℕ) : sectionSum d a (b+c) = sectionSum d a b + sectionSum d (a+b) c := by
  unfold sectionSum; rw [←List.range'_append (s:=a) (m:=b) (n:=c) (step:=1)]; simp only [one_mul,List.filter_append,List.map_append,List.sum_append]
theorem total_section (d : Bool) : (indices.map (val d)).sum = sectionSum d 0 78125 := by simp only [indices,List.range_eq_range',sectionSum]
end E7Spin12Sp1InstantonComplex.QuarticSumBits
