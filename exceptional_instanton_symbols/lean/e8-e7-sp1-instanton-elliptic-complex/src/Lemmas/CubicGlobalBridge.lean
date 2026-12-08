import Lemmas.CubicBlockAssembly
import Lemmas.CubicPairPart1
import Lemmas.CubicPairPart2
import Lemmas.CubicPairPart3
namespace E8E7Sp1InstantonComplex.Replay
private theorem chunk_all (k : ℕ) (hk : k<17) : pairChunk k=true := by
  by_cases a : k<4; exact pairPart0 ⟨k,a⟩
  by_cases b : k<8
  · have hh := pairPart1 ⟨k-4,by omega⟩; change pairChunk (4+(k-4))=true at hh; rwa [show 4+(k-4)=k by omega] at hh
  by_cases c : k<12
  · have hh := pairPart2 ⟨k-8,by omega⟩; change pairChunk (8+(k-8))=true at hh; rwa [show 8+(k-8)=k by omega] at hh
  have hh := pairPart3 ⟨k-12,by omega⟩; change pairChunk (12+(k-12))=true at hh; rwa [show 12+(k-12)=k by omega] at hh
theorem pairs_eq (g : G) : pairs g = pairsSpec g := by
  have hg := g.isLt
  have hh := List.all_eq_true.mp (chunk_all (g.val/8) (by change g.val<136 at hg; omega)) (g.val%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have he : Fin.ofNat 136 (8*(g.val/8)+g.val%8) = g := Fin.ext (by change (8*(g.val/8)+g.val%8)%136=g.val; rw [Nat.div_add_mod,Nat.mod_eq_of_lt g.isLt])
  change decide (pairs (Fin.ofNat 136 _) = pairsSpec _) = true at hh; rw [he] at hh; exact of_decide_eq_true hh
end E8E7Sp1InstantonComplex.Replay
namespace E8E7Sp1InstantonComplex.CubicDictionary
theorem ideal_block_sum (e d : Bool) : idealDim e 3 d = ((keys e).map fun w => Module.finrank ℂ (Sparse.space (Replay.cubBlock d e w))).sum := ideal_block_sum_of_pairs Replay.pairs_eq e d
end E8E7Sp1InstantonComplex.CubicDictionary
