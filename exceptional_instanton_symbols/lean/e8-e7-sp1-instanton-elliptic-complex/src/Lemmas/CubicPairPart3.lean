import Lemmas.CubicPairPart0
namespace E8E7Sp1InstantonComplex.Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
private theorem a12 : pairChunk 12 = true := by decide +kernel
private theorem a13 : pairChunk 13 = true := by decide +kernel
private theorem a14 : pairChunk 14 = true := by decide +kernel
private theorem a15 : pairChunk 15 = true := by decide +kernel
private theorem a16 : pairChunk 16 = true := by decide +kernel
attribute [local irreducible] pairChunk
theorem pairPart3 (i : Fin 5) : pairChunk (12+i.val)=true := by fin_cases i; exact a12; exact a13; exact a14; exact a15; exact a16
end E8E7Sp1InstantonComplex.Replay
