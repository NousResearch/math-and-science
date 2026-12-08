import Lemmas.CubicPairPart0
namespace E8E7Sp1InstantonComplex.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem a4 : pairChunk 4 = true := by decide +kernel
private theorem a5 : pairChunk 5 = true := by decide +kernel
private theorem a6 : pairChunk 6 = true := by decide +kernel
private theorem a7 : pairChunk 7 = true := by decide +kernel
attribute [local irreducible] pairChunk
theorem pairPart1 (i : Fin 4) : pairChunk (4+i.val)=true := by fin_cases i; exact a4; exact a5; exact a6; exact a7
end E8E7Sp1InstantonComplex.Replay
