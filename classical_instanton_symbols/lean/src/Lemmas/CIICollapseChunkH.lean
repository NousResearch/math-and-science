import Lemmas.CIICollapseChunkA
namespace CartanClassicalInstantonSymbols
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
theorem c3_chunk_h (i : Fin 4) : (c3blk (28+i.val)).all c3test = true := by fin_cases i <;> decide +kernel
end CartanClassicalInstantonSymbols
