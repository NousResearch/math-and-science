import Lemmas.CIICollapseCert
namespace CartanClassicalInstantonSymbols
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
def c3blk (i : ℕ) := (c3quads.drop (16*i)).take 16
theorem c3_chunk_a (i : Fin 4) : (c3blk i).all c3test = true := by fin_cases i <;> decide +kernel
end CartanClassicalInstantonSymbols
