import Lemmas.SplitDefs
namespace E6Su6Sp1InstantonComplex
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem weights_injective : Function.Injective wt := by
  change ∀ ⦃i j : Fin 40⦄, wt i = wt j → i = j
  decide +kernel
end E6Su6Sp1InstantonComplex
