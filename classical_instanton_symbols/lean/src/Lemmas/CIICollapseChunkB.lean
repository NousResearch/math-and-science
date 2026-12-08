import Lemmas.CIICollapseCert
namespace CartanClassicalInstantonSymbols
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
theorem c3_chunk_b (i : Fin 4) : ((c3quads.drop (16*(4+i.val))).take 16).all c3test = true := by fin_cases i <;> decide +kernel
end CartanClassicalInstantonSymbols
