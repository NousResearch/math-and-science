import Lemmas.First
import Lemmas.Chain
import Lemmas.SymbolBounds
import Lemmas.Dimensions
namespace F4Sp3Sp1InstantonComplex
theorem forward_exact : Forward := by
  intro x hx
  obtain ⟨c0,c1,c2⟩ := chain_zero x
  obtain ⟨b1,b2,b3⟩ := symbol_bounds x hx
  obtain ⟨_,_,n2,_,_,n3⟩ := numeric_dims
  have h0 := d0_injective x hx
  have r0 := (d0 x).finrank_range_add_finrank_ker
  have r1 := (d1 x).finrank_range_add_finrank_ker
  have r2 := (d2 x).finrank_range_add_finrank_ker
  have r3 := (d3 x).finrank_range_add_finrank_ker
  rw [h0,finrank_bot,form_dimensions] at r0
  rw [form_dimensions] at r1
  norm_num [Nat.choose] at r0 r1
  refine ⟨h0,(Submodule.eq_of_le_of_finrank_le c0 ?_).symm,(Submodule.eq_of_le_of_finrank_le c1 ?_).symm,(Submodule.eq_of_le_of_finrank_le c2 ?_).symm⟩ <;> omega
end F4Sp3Sp1InstantonComplex
