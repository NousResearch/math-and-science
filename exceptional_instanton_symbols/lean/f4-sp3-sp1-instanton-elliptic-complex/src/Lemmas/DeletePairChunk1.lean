import Lemmas.DeletePairRows
namespace F4Sp3Sp1InstantonComplex.DeleteRank
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pair_row_chunk1 (g : Fin 3) : ∀ a b : Fin 28, a < b → val (pairRow ⟨3+g.val,by omega⟩) (28*a.val+b.val) = clipped ⟨3+g.val,by omega⟩ a b := by fin_cases g <;> decide +kernel
end F4Sp3Sp1InstantonComplex.DeleteRank
