import Lemmas.CubicSectorSum
namespace E8E7Sp1InstantonComplex.CubicDictionary
open Replay (gw wt cubIds cubBlock row3 cubIds_iff cubic_block_sum)
def srcWeight (e : Bool) (p : P e) := gw (RankRows.gen e p.2) + wt p.1.val
def keys (e : Bool) := ((sources e).map (srcWeight e)).dedup
private lemma gen_ok (e : Bool) (g : Fin (RankRows.nG e)) : e=false ∨ (RankRows.gen e g).val<133 := by cases e; exact Or.inl rfl; exact Or.inr g.isLt
private lemma gen_sur (e : Bool) (g : G) (hg : e=false ∨ g.val<133) : ∃ u : Fin (RankRows.nG e), RankRows.gen e u = g := by
  refine ⟨⟨g.val,?_⟩,rfl⟩; cases e <;> simp_all [RankRows.nG]
private lemma zero_row (g : G) : row3 true g 0 = [] := by simp [row3]
private theorem vec_perm {a b : Sparse.Row} (h : a.Perm b) : Sparse.vec a = Sparse.vec b := by funext n; exact congrArg (Int.cast : ℤ → ℂ) ((h.map (fun p : ℕ × ℤ => if p.1=n then p.2 else 0)).sum_eq)
theorem ideal_block_sum_of_pairs (hc : ∀ g, Replay.pairs g = Replay.pairsSpec g) (e d : Bool) : idealDim e 3 d = ((keys e).map fun w => Module.finrank ℂ (Sparse.space (cubBlock d e w))).sum := by
  rw [idealDim_packed,←cubic_block_sum d e (keys e) (List.nodup_dedup _)]; apply congrArg (fun S : Submodule ℂ (ℕ → ℂ) => Module.finrank ℂ S)
  apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    rw [vec_perm (row3_perm _ _ _ (hc _))]
    by_cases h : d=false ∨ p.1.val ≠ 0
    · apply Submodule.subset_span; refine ⟨_,List.mem_flatMap.mpr ⟨srcWeight e p,List.mem_dedup.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩),List.mem_map.mpr ⟨(RankRows.gen e p.2,p.1.val),?_,rfl⟩⟩,rfl⟩
      exact (cubIds_iff d e _ _ _).mpr ⟨p.1.isLt,gen_ok _ _,h,rfl⟩
    · have hd : d=true := by cases d <;> simp_all
      have hp0 : p.1.val=0 := not_not.mp (fun hn => h (Or.inr hn))
      rw [hd,hp0,zero_row,show Sparse.vec [] = 0 by funext n; simp [Sparse.vec,Sparse.val]]; exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr; rintro _ ⟨r,hr,rfl⟩; obtain ⟨w,_,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨⟨g,a⟩,hm,rfl⟩ := List.mem_map.mp hr; obtain ⟨ha,hg,_,_⟩ := (cubIds_iff d e w g a).mp hm
    obtain ⟨u,rfl⟩ := gen_sur e g hg; let p : P e := (⟨a,ha⟩,u)
    have he := vec_perm (row3_perm d e p (hc _)); rw [←he]
    exact Submodule.subset_span ⟨_,List.mem_map.mpr ⟨p,sources_cover e p,rfl⟩,rfl⟩
end E8E7Sp1InstantonComplex.CubicDictionary
