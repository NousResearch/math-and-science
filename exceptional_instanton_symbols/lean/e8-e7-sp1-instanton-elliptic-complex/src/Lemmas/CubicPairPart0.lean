import Lemmas.RankPairs
namespace E8E7Sp1InstantonComplex.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def pairChunk (k : ℕ) := (List.range 8).all fun j => let g := Fin.ofNat 136 (8*k+j); decide (pairs g = pairsSpec g)
private theorem a0 : pairChunk 0 = true := by decide +kernel
private theorem a1 : pairChunk 1 = true := by decide +kernel
private theorem a2 : pairChunk 2 = true := by decide +kernel
private theorem a3 : pairChunk 3 = true := by decide +kernel
attribute [local irreducible] pairChunk
theorem pairPart0 (i : Fin 4) : pairChunk i.val=true := by fin_cases i; exact a0; exact a1; exact a2; exact a3
end E8E7Sp1InstantonComplex.Replay
