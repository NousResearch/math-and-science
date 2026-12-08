import Lemmas.QcInherited66
import Lemmas.QcDeletedKey
namespace E7Su8InstantonComplex.QcDelSum
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
def digits : List ℤ := [0,1,2,3,4]
def halves : List (List ℤ) := digits.flatMap fun a => digits.flatMap fun b => digits.flatMap fun c => digits.map fun d => [a,b,c,d]
def sort4 (a : List ℤ) := a.insertionSort (· ≤ ·)
def sorted := halves.map sort4
def histOf (l : List (List ℤ)) := l.dedup.map (fun a => (a,@List.count _ instBEqOfDecidableEq a l))
def hist := histOf sorted
lemma memhalf (a b c d : ℤ) (ha : 0 ≤ a ∧ a ≤ 4) (hb : 0 ≤ b ∧ b ≤ 4) (hc : 0 ≤ c ∧ c ≤ 4) (hd : 0 ≤ d ∧ d ≤ 4) : [a,b,c,d] ∈ halves := by
  have dig (x : ℤ) (hx : 0 ≤ x ∧ x ≤ 4) : x ∈ digits := by simp [digits]; omega
  exact List.mem_flatMap.mpr ⟨_,dig _ ha,List.mem_flatMap.mpr ⟨_,dig _ hb,List.mem_flatMap.mpr ⟨_,dig _ hc,List.mem_map.mpr ⟨_,dig _ hd,rfl⟩⟩⟩⟩
lemma hlen {a : List ℤ} (ha : a ∈ halves) : a.length = 4 := by
  obtain ⟨x,_,y,_,z,_,u,_,rfl⟩ := (show ∃ x ∈ digits, ∃ y ∈ digits, ∃ z ∈ digits, ∃ u ∈ digits, [x,y,z,u]=a by simpa [halves] using ha); rfl
private lemma nd : halves.Nodup := by apply List.Pairwise.nodup (r:=(· < ·)); apply List.IsChain.pairwise; decide +kernel
private theorem group (l : List (List ℤ)) (f : List ℤ → ℕ) : (l.map f).sum = ((histOf l).map (fun p => p.2*f p.1)).sum := by
  rw [Finset.sum_list_map_count,histOf,List.map_map]
  have ks : l.dedup.toFinset = l.toFinset := by ext a; simp
  rw [←ks,List.sum_toFinset _ (List.nodup_dedup _)]; rfl
attribute [local irreducible] halves
lemma halfsum (f : List ℤ → ℕ) : (∑ a ∈ halves.toFinset, f (sort4 a)) = (hist.map (fun p => p.2*f p.1)).sum := by
  rw [List.sum_toFinset _ nd]; apply Eq.trans _ (group sorted f); simp [sorted,List.map_map,Function.comp_def]
end E7Su8InstantonComplex.QcDelSum
