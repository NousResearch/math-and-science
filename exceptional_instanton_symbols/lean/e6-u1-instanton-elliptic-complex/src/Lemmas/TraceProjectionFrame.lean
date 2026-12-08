import Lemmas.TraceDual
import Lemmas.TFGram0
import Lemmas.TFGram1
import Lemmas.TFGram2
import Lemmas.TFGram3
import Lemmas.TFGram4
import Lemmas.TFGram5
import Lemmas.TFGram6
import Lemmas.TFGram7
import Lemmas.TFGram8
import Lemmas.TFGram9
namespace E6InstantonComplex
open scoped TensorProduct
lemma tfGram (i j : TFLabel) : inner ℝ (tfPrimal i) (tfPrimal j) = (tfG i j : ℝ) := by
  apply tfFullGram; intro b; fin_cases b
  · exact tfGram0
  · exact tfGram1
  · exact tfGram2
  · exact tfGram3
  · exact tfGram4
  · exact tfGram5
  · exact tfGram6
  · exact tfGram7
  · exact tfGram8
  · exact tfGram9
lemma tfReconstruct (a : e6u1Subspace) : ∑ i, inner ℝ a (tfPrimal i) • tfDual i = a := tfReconstruct_of_gram tfGram a
lemma tfProjection (w : Form 2) : e6u1Subspace.orthogonalProjectionOnto w = ∑ i, inner ℝ w (tfPrimal i : Form 2) • tfDual i := by
  rw [← tfReconstruct (e6u1Subspace.orthogonalProjectionOnto w)]
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
lemma tfCross (x y : V) (u v : Form 1) : inner ℝ (traceCross (x ⊗ₜ[ℝ] u)) (y ⊗ₜ[ℝ] v) = ∑ i, inner ℝ (wedge1 y u) (tfPrimal i : Form 2) * inner ℝ (tfDual i : Form 2) (wedge1 x v) := traceCross_gram tfPrimal tfDual tfReconstruct x y u v
end E6InstantonComplex
