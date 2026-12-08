import Lemmas.CoordDims
import Lemmas.SplitDimensions
import Lemmas.SplitTwo
import Lemmas.SuThree
import Lemmas.FullThree
namespace E6Su6Sp1InstantonComplex
theorem numeric_dims : Module.finrank ℝ su6Subspace = 35 ∧ Module.finrank ℝ su6sp1Subspace = 38 ∧ Module.finrank ℝ Q2 = 742 ∧ Module.finrank ℝ W3_su6 = 1400 ∧ Module.finrank ℝ W3 = 1480 ∧ Module.finrank ℝ Q3 = 8400 := by
  obtain ⟨a,b,c,d⟩ := split_dimensions
  obtain ⟨a',b'⟩ := split_two
  have ha := a.trans a'
  have hb := b.trans b'
  have hc := c.trans su_three
  have hd := d.trans full_three
  have h2 := su6sp1Subspace.finrank_add_finrank_orthogonal
  have h3 := W3.finrank_add_finrank_orthogonal
  change _ + Module.finrank ℝ Q2 = _ at h2
  change _ + Module.finrank ℝ Q3 = _ at h3
  rw [form_dimensions,hb] at h2
  rw [form_dimensions,hd] at h3
  norm_num [Nat.choose] at h2 h3
  exact ⟨ha,hb,by omega,hc,hd,by omega⟩
end E6Su6Sp1InstantonComplex
