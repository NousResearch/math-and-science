import Lemmas.CoordDims
import Lemmas.SplitDimensions
import Lemmas.SplitTwo
import Lemmas.Cubic
namespace E7Spin12Sp1InstantonComplex
theorem numeric_dims : Module.finrank ℝ spin12Subspace = 66 ∧ Module.finrank ℝ spin12sp1Subspace = 69 ∧ Module.finrank ℝ Q2 = 1947 ∧ Module.finrank ℝ W3_spin12 = 4224 ∧ Module.finrank ℝ W3 = 4352 ∧ Module.finrank ℝ Q3 = 37312 := by
  obtain ⟨a,b,c,d⟩ := split_dimensions
  have ha := a.trans split_two.1
  have hb := b.trans split_two.2.1
  have hc := c.trans cubic_ranks.1
  have hd := d.trans cubic_ranks.2.1
  have h2 := spin12sp1Subspace.finrank_add_finrank_orthogonal
  have h3 := W3.finrank_add_finrank_orthogonal
  change _ + Module.finrank ℝ Q2 = _ at h2
  change _ + Module.finrank ℝ Q3 = _ at h3
  rw [form_dimensions,hb] at h2
  rw [form_dimensions,hd] at h3
  norm_num [Nat.choose] at h2 h3
  exact ⟨ha,hb,by omega,hc,hd,by omega⟩
theorem strict_jump : W3_spin12 < W3 ∧ Module.finrank ℝ W3 = Module.finrank ℝ W3_spin12 + 128 := by
  obtain ⟨_,_,_,hs,hf,_⟩ := numeric_dims
  refine ⟨lt_of_le_of_ne (Submodule.span_mono ?_) (fun h => ?_), by omega⟩
  · rintro t ⟨x,a,ha,e⟩; exact ⟨x,a,le_sup_left (b := Submodule.span ℝ (Set.range sp1Form)) ha,e⟩
  · rw [h] at hs; omega
end E7Spin12Sp1InstantonComplex
