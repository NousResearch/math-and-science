import Lemmas.SplitModel
namespace E8E7Sp1InstantonComplex
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem distance_sep (m i : Fin 112) : distance m i = 0 ↔ i = m := by
  revert m i
  decide +kernel
end E8E7Sp1InstantonComplex
