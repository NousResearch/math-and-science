import Lemmas.QuarticSectorIds
import Lemmas.QuarticSectorSwap
namespace E8E7Sp1InstantonComplex.QuarticDictionary
open Replay (quadIds_iff row4 quartBlock gw wt G row4_swap)
set_option maxRecDepth 8192
private lemma sorted_mem (d : Bool) (l : List ℕ) (hc : ∀ (g : G) (a b : ℕ), a < b → b < 112 → (d=false ∨ a≠0) → gw g + wt a + wt b ∈ l) (g : G) (a b : ℕ) (hab : a<b) (hb : b<112) : Sparse.vec (row4 d g a b) ∈ Sparse.space (l.flatMap (quartBlock d)) := by
  by_cases hd : d=false ∨ a≠0
  · apply Submodule.subset_span; refine ⟨_,List.mem_flatMap.mpr ⟨_,hc g a b hab hb hd,List.mem_map.mpr ⟨(g,a,b),(quadIds_iff _ _ _ _ _).mpr ⟨hab,hb,hd,rfl⟩,rfl⟩⟩,rfl⟩
  · have hd1 : d=true := by cases d <;> simp_all
    have ha : a=0 := by tauto
    rw [hd1,ha,show row4 true g 0 b = [] by simp [row4],show Sparse.vec [] = 0 by funext n; simp [Sparse.vec,Sparse.val]]; exact Submodule.zero_mem _
theorem space4_of_cover (d : Bool) (l : List ℕ) (hc : ∀ (g : G) (a b : ℕ), a < b → b < 112 → (d=false ∨ a≠0) → gw g + wt a + wt b ∈ l) : Sparse.space (fastRows4 false d) = Sparse.space (l.flatMap (quartBlock d)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩; obtain ⟨⟨a,b,u⟩,_,rfl⟩ := List.mem_map.mp hr
    let g := RankRows.gen false u
    change Sparse.vec (row4 d g a.val b.val) ∈ _
    rcases lt_trichotomy a.val b.val with hab|hab|hab
    · exact sorted_mem d l hc g _ _ hab b.isLt
    · rw [hab,neg_eq_self.mp (row4_swap d g b.val b.val b.isLt b.isLt).symm]; exact Submodule.zero_mem _
    · rw [row4_swap d g _ _ a.isLt b.isLt]; exact Submodule.neg_mem _ (sorted_mem d l hc g _ _ hab a.isLt)
  · apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩; obtain ⟨w,_,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨⟨g,a,b⟩,hg,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hab,hb,_,_⟩ := (quadIds_iff d w g a b).mp hg
    let p : QP false := (⟨a,hab.trans hb⟩,⟨b,hb⟩,g)
    exact Submodule.subset_span ⟨_,List.mem_map.mpr ⟨p,sources4_cover _ p,rfl⟩,rfl⟩
end E8E7Sp1InstantonComplex.QuarticDictionary
