import Lemmas.QuarticSectorIds
import Lemmas.QuarticSectorSupport
namespace E8E7Sp1InstantonComplex.Replay
theorem quartic_block_sum (d : Bool) (l : List ℕ) (hn : l.Nodup) : Module.finrank ℂ (Sparse.space (l.flatMap (quartBlock d))) = (l.map (fun w => Module.finrank ℂ (Sparse.space (quartBlock d w)))).sum := by
  apply rank_blocks _ _ keyWt4 hn
  intro w r hr q hq; obtain ⟨⟨g,a,b⟩,hm,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hab,hb,_,hw⟩ := (quadIds_iff d w g a b).mp hm
  exact (row4_support d g a b (hab.trans hb) hb q hq).trans hw
end E8E7Sp1InstantonComplex.Replay
