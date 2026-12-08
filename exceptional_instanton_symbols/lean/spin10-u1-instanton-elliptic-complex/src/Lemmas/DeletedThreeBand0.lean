import Lemmas.DeletedCubic
namespace Spin10InstantonComplex
set_option maxHeartbeats 9600000 in
set_option maxRecDepth 30000 in
theorem deletedThree_band0 : ∀ i : Fin 8, SparseRank.rank (dGens.map (dCol (⟨i.val,by omega⟩))) = 45 := by decide +kernel
end Spin10InstantonComplex
