import Lemmas.QuarticSectorIds
namespace E8E7Sp1InstantonComplex.QuarticDictionary
open Replay (gw wt G)
private def distinct4 (xs : List ℕ) : List ℕ := (Std.TreeSet.ofList xs).toList
private lemma distinct4_mem (xs : List ℕ) (n : ℕ) : n ∈ distinct4 xs ↔ n ∈ xs := by simp [distinct4,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList]
private lemma distinct4_nodup (xs : List ℕ) : (distinct4 xs).Nodup := by
  exact Std.TreeSet.distinct_toList.imp (fun h e => h (by simp [e]))
def gTags4 : List ℕ := distinct4 ((List.finRange 136).map gw)
def axisTags4 : List ℕ := distinct4 ((List.range 112).flatMap (fun b => (List.range b).map (fun a => wt a + wt b)))
def keys4 : List ℕ := distinct4 (gTags4.flatMap (fun u => axisTags4.map (fun v => u+v)))
lemma keys4_nodup : keys4.Nodup := distinct4_nodup _
theorem mem_keys4 (w : ℕ) : w ∈ keys4 ↔ ∃ (g : G) (a b : ℕ), a < b ∧ b < 112 ∧ gw g + wt a + wt b = w := by
  constructor
  · intro hm; obtain ⟨u,hu,hm⟩ := List.mem_flatMap.mp ((distinct4_mem _ _).mp hm)
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp ((distinct4_mem _ _).mp hu)
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp ((distinct4_mem _ _).mp hv)
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact ⟨g,a,b,List.mem_range.mp ha,List.mem_range.mp hb,Nat.add_assoc ..⟩
  · rintro ⟨g,a,b,hab,hb,rfl⟩
    apply (distinct4_mem _ _).mpr; apply List.mem_flatMap.mpr
    refine ⟨gw g,(distinct4_mem _ _).mpr (List.mem_map.mpr ⟨g,List.mem_finRange _,rfl⟩),List.mem_map.mpr ⟨wt a + wt b,?_,by omega⟩⟩
    exact (distinct4_mem _ _).mpr (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr hb,List.mem_map.mpr ⟨a,List.mem_range.mpr hab,rfl⟩⟩)
end E8E7Sp1InstantonComplex.QuarticDictionary
