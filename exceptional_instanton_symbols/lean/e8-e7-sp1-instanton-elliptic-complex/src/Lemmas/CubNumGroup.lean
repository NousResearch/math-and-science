import Lemmas.CubNumLabels
namespace E8E7Sp1InstantonComplex.CubNum
open Replay
open CubicDictionary (ideal_fast fastRows P sources_cover)
set_option maxHeartbeats 0
set_option maxRecDepth 8192
private lemma xorBound {x y : Nat} (hx : x<512) (hy : y<512) : x ^^^ y <512 := Nat.xor_lt_two_pow (n:=9) hx hy
private lemma cancel (a b : Nat) : (a ^^^ b) ^^^ b = a := by rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
private def coord (n : Nat) := lab (n%112) ^^^ lab (n/112%112) ^^^ lab (n/(112*112))
private lemma coord_add (i j k : Nat) (hi : i<112) (hj : j<112) : coord (add3 i j k) = lab i ^^^ lab j ^^^ lab k := by unfold coord add3; rw [show (i+112*(j+112*k))%112=i by omega,show (i+112*(j+112*k))/112%112=j by omega,show (i+112*(j+112*k))/(112*112)=k by omega]
private lemma taggedRow (g : G) (a : Nat) (ha : a<112) (d : Bool) (q : Nat × Int) (hq : q ∈ row3 d g a) : coord q.1 = lab a ^^^ tg g := by
  obtain ⟨⟨i,j,v⟩,hp,h⟩ := List.mem_filterMap.mp hq
  obtain ⟨he,hi,hj⟩ := (spec₂ g).2 _ hp
  change lab i ^^^ lab j = tg g at he; change i<112 at hi; change j<112 at hj
  dsimp only at h; split_ifs at h <;> try contradiction
  all_goals cases h <;> simp only [coord_add _ _ _ ha hi,coord_add _ _ _ hi ha,coord_add _ _ _ hi hj,←he] <;> ac_rfl
private lemma memIds (b : Nat) (hb : b<512) (g : G) (a : Nat) : (g,a) ∈ ids b ↔ a<112 ∧ lab a ^^^ tg g=b := by
  constructor
  · intro hm; obtain ⟨g',_,hh⟩ := List.mem_filterMap.mp hm; dsimp only at hh; split at hh <;> try contradiction
    cases hh; rename_i h; refine ⟨h,?_⟩; rw [spec₃ (xorBound hb (spec₂ _).1) h,cancel]
  · rintro ⟨ha,rfl⟩; refine List.mem_filterMap.mpr ⟨g,List.mem_finRange g,?_⟩; simp [cancel,(spec₁ a ha).1,ha]
private lemma gen_ok (e : Bool) (g : Fin (RankRows.nG e)) : ¬ (e && (RankRows.gen e g).val>=133) = true := by cases e <;> simp_all [RankRows.gen,RankRows.nG]; omega
private lemma gen_sur (e : Bool) (g : G) (hg : ¬(e && g.val>=133) = true) : ∃ u : Fin (RankRows.nG e), RankRows.gen e u = g := by refine ⟨⟨g.val,?_⟩,rfl⟩; cases e <;> simp_all [RankRows.nG]
theorem grouped (e d : Bool) : idealDim e 3 d = ((List.range 512).map (fun b => Module.finrank ℂ (Sparse.space (rows e d b)))).sum := by
  rw [ideal_fast,←Replay.rank_blocks _ _ coord List.nodup_range]
  · apply congrArg (fun S : Submodule ℂ (Nat → ℂ) => Module.finrank ℂ S); unfold Sparse.space; apply congrArg (Submodule.span ℂ); ext x; constructor
    · rintro ⟨r,hr,rfl⟩; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
      let g := RankRows.gen e p.2; let a := p.1.val
      have hb := xorBound (spec₁ a p.1.isLt).2 (spec₂ g).1
      refine ⟨_,List.mem_flatMap.mpr ⟨lab a ^^^ tg g,List.mem_range.mpr hb,?_⟩,rfl⟩; simp only [rows,ite_eq_left hb]
      refine List.mem_filterMap.mpr ⟨(g,a),(memIds _ hb _ _).mpr ⟨p.1.isLt,rfl⟩,?_⟩; simp [g,gen_ok,a]
    · rintro ⟨r,hr,rfl⟩; obtain ⟨b,hb,hr⟩ := List.mem_flatMap.mp hr; have hb := List.mem_range.mp hb; simp only [rows,ite_eq_left hb] at hr; obtain ⟨⟨g,a⟩,hm,h⟩ := List.mem_filterMap.mp hr; dsimp only at h; split at h <;> try contradiction
      rename_i hg; cases h; obtain ⟨u,rfl⟩ := gen_sur e g hg; let p : P e := (⟨a,((memIds _ hb _ _).mp hm).1⟩,u)
      exact ⟨_,List.mem_map.mpr ⟨p,sources_cover _ _,rfl⟩,rfl⟩
  · intro b r hr q hq; by_cases hb : b<512
    · simp only [rows,ite_eq_left hb] at hr; obtain ⟨⟨g,a⟩,hm,h⟩ := List.mem_filterMap.mp hr; dsimp only at h; split at h <;> try contradiction
      cases h; obtain ⟨ha,he⟩ := (memIds b hb g a).mp hm; exact (taggedRow g a ha d _ hq).trans he
    · simp [rows,hb] at hr
end E8E7Sp1InstantonComplex.CubNum
