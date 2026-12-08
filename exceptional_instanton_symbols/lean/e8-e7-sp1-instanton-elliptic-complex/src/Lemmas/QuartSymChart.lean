import Lemmas.QuarticSectorSwap
import Lemmas.QuarticSectorIds
namespace E8E7Sp1InstantonComplex.QuartSym
open Replay QuarticDictionary
abbrev SrcQ := QP false
abbrev rt (d : Bool) (p : SrcQ) := row4 d (RankRows.gen false p.2.2) p.1.val p.2.1.val
abbrev tagS (p : SrcQ) := gw (RankRows.gen false p.2.2) + wt p.1.val + wt p.2.1.val
def selRows (d : Bool) (n : ℕ) := (sources4 false).map fun p => if tagS p = n then rt d p else []
private lemma vz : Sparse.vec [] = 0 := by funext i; simp [Sparse.vec,Sparse.val]
private lemma touch {d : Bool} {n : ℕ} {a b : ℕ} (g : G) (hab : a<b) (hb : b<112) (hw : gw g + wt a + wt b = n) : Sparse.vec (row4 d g a b) ∈ Sparse.space (quartBlock d n) := by
  by_cases hd : d=false ∨ a≠0
  · apply Submodule.subset_span; exact ⟨_,List.mem_map.mpr ⟨(g,a,b),(quadIds_iff ..).mpr ⟨hab,hb,hd,hw⟩,rfl⟩,rfl⟩
  · have e : d=true := by cases d <;> simp_all
    have h : a=0 := by tauto
    subst d; subst a; simp [row4,vz]
lemma chart_space (d : Bool) (n : ℕ) : Sparse.space (selRows d n) = Sparse.space (quartBlock d n) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    split <;> rename_i hh
    · let g := RankRows.gen false p.2.2; let a := p.1.val; let b := p.2.1.val
      have ha : a<112 := p.1.isLt; have hb : b<112 := p.2.1.isLt
      change gw g + wt a + wt b = n at hh; change Sparse.vec (row4 d g a b) ∈ _
      rcases lt_trichotomy a b with h|h|h
      · exact touch g h hb hh
      · rw [h]; rw [neg_eq_self.mp (row4_swap d g b b hb hb).symm]; exact Submodule.zero_mem _
      · rw [row4_swap d g a b ha hb]; apply Submodule.neg_mem; apply touch g h ha; omega
    · rw [vz]; exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩; obtain ⟨⟨g,a,b⟩,hm,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hab,hb,hd,hw⟩ := (quadIds_iff d n g a b).mp hm
    let p : SrcQ := (⟨a,by omega⟩,⟨b,hb⟩,⟨g.val,g.isLt⟩)
    apply Submodule.subset_span; refine ⟨_,List.mem_map.mpr ⟨p,sources4_cover _ _,?_⟩,rfl⟩
    change (if gw g + wt a + wt b = n then row4 d g a b else []) = _; rw [ite_eq_left hw]
end E8E7Sp1InstantonComplex.QuartSym
