import Lemmas.CubicPairPart0
namespace E8E7Sp1InstantonComplex.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem a8 : pairChunk 8 = true := by decide +kernel
private theorem a9 : pairChunk 9 = true := by decide +kernel
private theorem a10 : pairChunk 10 = true := by decide +kernel
private theorem a11 : pairChunk 11 = true := by decide +kernel
attribute [local irreducible] pairChunk
theorem pairPart2 (i : Fin 4) : pairChunk (8+i.val)=true := by fin_cases i; exact a8; exact a9; exact a10; exact a11
end E8E7Sp1InstantonComplex.Replay
