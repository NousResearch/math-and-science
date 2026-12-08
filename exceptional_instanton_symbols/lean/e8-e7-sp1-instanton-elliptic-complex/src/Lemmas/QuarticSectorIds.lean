import Lemmas.QuarticFast
namespace E8E7Sp1InstantonComplex.Replay
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem inverseWt4 : ∀ i : Fin 112, winv (wt i.val) = some i.val := by decide +kernel
theorem quadIds_iff (d : Bool) (w : ℕ) (g : G) (a b : ℕ) : (g,a,b) ∈ quadIds d w ↔ a < b ∧ b < 112 ∧ (d = false ∨ a ≠ 0) ∧ gw g + wt a + wt b = w := by
  constructor
  · intro hm; obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hm
    obtain ⟨x,_,hx⟩ := List.mem_filterMap.mp hj
    split at hx <;> try contradiction
    obtain ⟨y,hy,hh⟩ := Option.bind_eq_some_iff.mp hx
    split at hh <;> try contradiction
    cases hh
    have hb : b < 112 := List.mem_range.mp (List.mem_of_find?_eq_some hy)
    have ht : wt b = w - (gw g + wt a) := beq_iff_eq.mp (List.find?_some (p:=fun i => wt i == w - (gw g + wt a)) hy)
    rename_i hguard _
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,not_or,not_lt] at hguard
    refine ⟨by assumption,hb,?_,by omega⟩; cases d <;> simp_all
  · rintro ⟨hab,hb,hd,rfl⟩; apply List.mem_flatMap.mpr; refine ⟨g,List.mem_finRange _,List.mem_filterMap.mpr ⟨a,List.mem_range.mpr (by omega),?_⟩⟩
    have hw : winv (gw g + wt a + wt b - (gw g + wt a)) = some b := by simpa using inverseWt4 ⟨b,hb⟩
    cases d <;> simp_all
end E8E7Sp1InstantonComplex.Replay
