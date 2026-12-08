import Lemmas.ThreeWeight
import Lemmas.ThreePairs
import Lemmas.ThreeSum
namespace E6Sp4InstantonComplex.ThreeRow
private theorem union (d : Bool) : ThreeEC.space (ids.map (liftRow d)) = ThreeEC.space ((List.range 8).flatMap (block d)) := by
  unfold ThreeEC.space; congr 2; ext r; constructor
  · intro h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact List.mem_flatMap.mpr ⟨tagP p,List.mem_range.mpr (Nat.mod_lt _ (by decide)),List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨hp,by simp⟩,rfl⟩⟩
  · intro h; obtain ⟨b,_,h⟩ := List.mem_flatMap.mp h; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h; exact List.mem_map.mpr ⟨p,(List.mem_filter.mp hp).1,rfl⟩
theorem rank_from_checks (d : Bool) (hc : ∀ b : Fin 8, OK d b) : Module.finrank ℂ (target d) = ((List.range 8).map (expected d)).sum := by
  rw [rank_space]
  have he (p : U × G) : raw d p = liftRow d p := by simp only [raw,liftRow,fast3_of p (pairs_eq _)]
  rw [show (ids.map (raw d)) = ids.map (liftRow d) from List.map_congr_left (fun p _ => he p),union]
  rw [rank_blocks (List.range 8) (block d) tag (by decide) (by
    intro b r hr q hq; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    have hb : tagP p = b := beq_iff_eq.mp (List.mem_filter.mp hp).2
    apply Eq.trans _ hb; apply support; cases d
    · exact hq
    · exact (List.mem_filter.mp hq).1)]
  congr 1; apply List.map_congr_left; intro b hb
  exact ThreeEC.table_rank (hc ⟨b,List.mem_range.mp hb⟩)
end E6Sp4InstantonComplex.ThreeRow
