import Lemmas.QuarticGlobalSpace
import Lemmas.QuarticGlobalKeys
import Lemmas.QuarticSectorSum
namespace E8E7Sp1InstantonComplex.QuarticDictionary
open Replay (quartBlock)
theorem space4_blocks (d : Bool) : Sparse.space (fastRows4 false d) = Sparse.space (keys4.flatMap (quartBlock d)) :=
  space4_of_cover d keys4 (fun g a b hab hb _ => (mem_keys4 _).mpr ⟨g,a,b,hab,hb,rfl⟩)
theorem ideal4_block_sum (d : Bool) : idealDim false 4 d = (keys4.map (fun w => Module.finrank ℂ (Sparse.space (quartBlock d w)))).sum := by
  rw [ideal4_fast,space4_blocks,Replay.quartic_block_sum _ _ keys4_nodup]
end E8E7Sp1InstantonComplex.QuarticDictionary
