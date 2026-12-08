import Lemmas.QuarticSectorSupport
namespace E8E7Sp1InstantonComplex.QuartSym
open CubicDictionary QuarticDictionary
open private wt_add4 from Lemmas.QuarticSectorSupport
abbrev Src := QP false
def tag4 (p : Src) := Replay.gw (RankRows.gen false p.2.2) + Replay.wt p.1.val + Replay.wt p.2.1.val
lemma tuple_key (t : IncTuple 4) : Replay.keyWt4 (key t) = ∑ l, Replay.wt (t.val l).val := by
  have hh : key t = Replay.add4 (t.val 0).val (t.val 1).val (t.val 2).val (t.val 3).val := by simp [key,pack,Fin.tail,Replay.add4]
  rw [hh,wt_add4 _ _ _ _ (t.val 0).isLt (t.val 1).isLt (t.val 2).isLt,Fin.sum_univ_four]
lemma val_out (d : Bool) (p : Src) (t : IncTuple 4) (h : (∑ l, Replay.wt (t.val l).val) ≠ tag4 p) : val (raw4 false d p) t = 0 := by
  apply List.sum_eq_zero; intro z hz; obtain ⟨⟨s,v⟩,hm,rfl⟩ := List.mem_map.mp hz
  have hn : s ≠ t := by
    rintro rfl; apply h; rw [←tuple_key]
    apply Replay.row4_support d _ _ _ p.1.isLt p.2.1.isLt (key s,v)
    exact (row4_perm false d p).mem_iff.mp (List.mem_map.mpr ⟨(s,v),hm,rfl⟩)
  simp [hn]
end E8E7Sp1InstantonComplex.QuartSym
