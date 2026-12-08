import Lemmas.First
import Lemmas.Chain
import Lemmas.Dimensions
import Lemmas.SplitBounds
import Lemmas.SplitTransport
import Lemmas.LowerExact
namespace E6Su6Sp1InstantonComplex
theorem forward_exact : Forward := by
  intro x hx
  obtain ⟨z,hz,_,_,h3⟩ := split_transport x hx
  have b3 := (split_bounds z hz).2.2
  obtain ⟨ea,eb,_,r2⟩ := exact_through_two x hx
  obtain ⟨_,_,_,_,_,n3⟩ := numeric_dims
  have r3 := (d3 x).finrank_range_add_finrank_ker
  exact ⟨d0_injective x hx,ea,eb,(Submodule.eq_of_le_of_finrank_le (chain_zero x).2.2 (by omega)).symm⟩
end E6Su6Sp1InstantonComplex
