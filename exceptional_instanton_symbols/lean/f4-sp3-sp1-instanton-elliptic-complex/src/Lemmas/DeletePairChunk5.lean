import Lemmas.DeletePairRows
namespace F4Sp3Sp1InstantonComplex.DeleteRank
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pair_row_chunk5 (g : Fin 3) : ∀ a b : Fin 28, a < b → val (pairRow ⟨15+g.val,by omega⟩) (28*a.val+b.val) = clipped ⟨15+g.val,by omega⟩ a b := by fin_cases g <;> decide +kernel
end F4Sp3Sp1InstantonComplex.DeleteRank
