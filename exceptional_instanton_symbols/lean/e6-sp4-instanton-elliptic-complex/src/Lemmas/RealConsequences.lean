import Lemmas.Transport
import Lemmas.SplitLower
import Lemmas.Dimensions
import Lemmas.Chain
import Lemmas.Injective
import Lemmas.Gap
namespace E6Sp4InstantonComplex
theorem proved_dims : Module.finrank ℝ sp4Subspace = 36 ∧ Module.finrank ℝ Q2 = 825 ∧ Module.finrank ℝ W3 = 1470 ∧ Module.finrank ℝ Q3 = 10010 := by
  have a := split_transport.1.1.trans two_ranks.1
  have b := split_transport.1.2.trans three_ranks.1
  have d := numeric_dims a b
  exact ⟨a,d.1,b,d.2⟩
theorem exact_through_two (x : V) (hx : x ≠ 0) : (d1 x).ker = (d0 x).range ∧ (d2 x).ker = (d1 x).range ∧ Module.finrank ℝ (d1 x).range = 41 ∧ Module.finrank ℝ (d2 x).range = 784 := by
  obtain ⟨z,hz,s,t,_⟩ := split_transport.2 x hx
  obtain ⟨b1,b2⟩ := split_lower_23 z hz
  obtain ⟨h0,h1,_⟩ := chain_zero x
  have n2 := proved_dims.2.1
  have r0 := (d0 x).finrank_range_add_finrank_ker
  have r1 := (d1 x).finrank_range_add_finrank_ker
  have r2 := (d2 x).finrank_range_add_finrank_ker
  rw [d0_injective x hx,finrank_bot,form_dims] at r0
  rw [form_dims] at r1
  norm_num [Nat.choose] at r0 r1
  have ea := (Submodule.eq_of_le_of_finrank_le h0 (by omega)).symm
  have eb := (Submodule.eq_of_le_of_finrank_le h1 (by omega)).symm
  rw [ea] at r1; rw [eb] at r2
  exact ⟨ea,eb,by omega,by omega⟩
theorem real_gap : Gap := compact_gap fun x hx => (exact_through_two x hx).2.1
end E6Sp4InstantonComplex
