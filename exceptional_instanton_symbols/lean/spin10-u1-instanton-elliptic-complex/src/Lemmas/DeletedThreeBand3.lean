import Lemmas.DeletedCubic
namespace Spin10InstantonComplex
set_option maxHeartbeats 9600000 in
set_option maxRecDepth 30000 in
theorem deletedThree_band3 : ∀ i : Fin 8, SparseRank.rank (dGens.map (dCol (⟨24+i.val,by omega⟩))) = ![41,41,41,45,41,45,45,45] i := by decide +kernel
end Spin10InstantonComplex
