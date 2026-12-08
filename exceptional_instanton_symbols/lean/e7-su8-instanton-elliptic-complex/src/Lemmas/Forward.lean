import Lemmas.LowerExact
import Lemmas.SplitBounds
namespace E7Su8InstantonComplex
theorem forward_exact : Forward := by
  intro x hx
  obtain ⟨z,hz,_,_,h3⟩ := split_transport x hx
  have b3 := (split_bounds z hz).2.2
  obtain ⟨a,b,_,r2⟩ := exact_through_two x hx
  have q := numeric_dims.2.2.2
  have r3 := (d3 x).finrank_range_add_finrank_ker
  exact ⟨d0_injective x hx,a,b,(Submodule.eq_of_le_of_finrank_le (chain_zero x).2.2 (by omega)).symm⟩
end E7Su8InstantonComplex
