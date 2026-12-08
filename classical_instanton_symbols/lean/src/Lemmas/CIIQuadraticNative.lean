import Lemmas.QuaternionBlockMetric
namespace CartanClassicalInstantonSymbols
open scoped Quaternion Matrix
open Matrix
variable {q : ℕ}
abbrev CiiInput (q : ℕ) := Fin q × Fin 4 → ℝ
noncomputable def ciiG (z w : ℍ) : ℝ := (z * star w).re
lemma ciiG_comm (z w : ℍ) : ciiG z w = ciiG w z := by simp [ciiG]; ring
lemma ciiG_adj (z b w : ℍ) : ciiG (w * star b) z = ciiG (z*b) w := by simp [ciiG]; ring
lemma ciiG_left_adj (a z w : ℍ) : ciiG (a*z) w = ciiG (star a*w) z := by simp [ciiG]; ring
@[simp] lemma ciiG_zero (w : ℍ) : ciiG 0 w = 0 := by simp [ciiG]
lemma ciiG_neg (z w : ℍ) : ciiG (-z) w = -ciiG z w := by simp [ciiG]
lemma ciiG_sub (z t w : ℍ) : ciiG (z-t) w = ciiG z w - ciiG t w := by simp only [ciiG,sub_mul,QuaternionAlgebra.re_sub]
lemma ciiG_sum {ι : Type*} [Fintype ι] (f : ι → ℍ) (w : ℍ) : ciiG (∑ i, f i) w = ∑ i, ciiG (f i) w := by
  unfold ciiG; rw [Finset.sum_mul]; exact map_sum (QuaternionAlgebra.reₗ (-1:ℝ) 0 (-1)) _ _
noncomputable def ciiPairR (i j : Fin q) (b : ℍ) (x y : CiiInput q) : ℝ := ciiG (rowPack _ y i*b) (rowPack _ x j) - ciiG (rowPack _ x i*b) (rowPack _ y j)
noncomputable def ciiSumL (a : ℍ) (x y : CiiInput q) : ℝ := ∑ i, ciiG (a*rowPack _ x i) (rowPack _ y i)
noncomputable def ciiSkewUnit (i j : Fin q) (b : ℍ) : Matrix (Fin q) (Fin q) ℍ := single i j b - star (single i j b)
lemma ciiSkewUnit_skew (i j : Fin q) (b : ℍ) : star (ciiSkewUnit i j b) = -ciiSkewUnit i j b := by simp [ciiSkewUnit]
lemma cii_dot_pack (x y : CiiInput q) : dotProduct x y = ∑ i, ciiG (rowPack _ x i) (rowPack _ y i) := by
  rw [dotProduct,Fintype.sum_prod_type]; apply Finset.sum_congr rfl; intro i _; rw [Fin.sum_univ_four]; simp [ciiG,rowPack]
lemma cii_action_raw (a : ℍ) (B : Matrix (Fin q) (Fin q) ℍ) (x y : CiiInput q) : dotProduct (ciiAction a B x) y = ciiSumL a x y - ∑ j, ∑ i, ciiG (rowPack _ x i * B i j) (rowPack _ y j) := by
  rw [cii_dot_pack]; unfold ciiAction; simp only [LinearEquiv.apply_symm_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,vecMul,dotProduct,ciiG_sub,ciiG_sum,Finset.sum_sub_distrib,ciiSumL]
lemma cii_action_pair (i j : Fin q) (b : ℍ) (x y : CiiInput q) : dotProduct (ciiAction 0 (ciiSkewUnit i j b) x) y = ciiPairR i j b x y := by
  have iteG (p : Prop) [Decidable p] (z t w : ℍ) : ciiG (if p then z else t) w = if p then ciiG z w else ciiG t w := by split <;> rfl
  rw [cii_action_raw]; simp only [ciiSkewUnit,Matrix.sub_apply,Matrix.star_apply,Matrix.single_apply,apply_ite star,star_zero,mul_sub,mul_ite,mul_zero,ciiG_sub,Finset.sum_sub_distrib]; simp [ciiSumL,ite_and,iteG,ciiPairR,ciiG_adj,Finset.sum_ite_irrel]
lemma cii_pair_sum (B : Matrix (Fin q) (Fin q) ℍ) (hB : star B = -B) (x y : CiiInput q) : ∑ j, ∑ i, ciiPairR i j (B i j) x y = -(2 * ∑ j, ∑ i, ciiG (rowPack _ x i * B i j) (rowPack _ y j)) := by
  have h (i j : Fin q) : ciiG (rowPack _ y i * B i j) (rowPack _ x j) = -ciiG (rowPack _ x j * B j i) (rowPack _ y i) := by
    have hb : star (B j i) = -B i j := congrFun (congrFun hB i) j
    have hh := ciiG_adj (rowPack _ x j) (B j i) (rowPack _ y i)
    rw [hb,mul_neg,ciiG_neg] at hh; linarith
  simp only [ciiPairR,h,Finset.sum_sub_distrib,Finset.sum_neg_distrib]; rw [Finset.sum_comm (f := fun j i => ciiG (rowPack _ x j * B j i) (rowPack _ y i))]; ring
lemma cii_native_of_skew (a : ℍ) (B : Matrix (Fin q) (Fin q) ℍ) (ha : star a = -a) (hB : star B = -B) (f : CiiInput q → CiiInput q → ℝ) (hf : ∀ x y, dotProduct (ciiAction a B x) y = f x y) (hs : ∀ x y, f x y = -f y x) : ∃ w ∈ K_CII1 q, ∀ x y, w ![x,y] = f x y := by
  let T := ciiActionL a B
  have hT (x y) : dotProduct (T x) y = -dotProduct x (T y) := by change dotProduct (ciiAction a B x) y = -dotProduct x (ciiAction a B y); rw [dotProduct_comm x,hf,hf,hs]
  refine ⟨twoFormOfSkew T hT,(cii_mem_iff_action _).2 ⟨a,B,ha,hB,fun _ _ => rfl⟩,hf⟩
lemma cii_pair_native (i j : Fin q) (b : ℍ) : ∃ w ∈ K_CII1 q, ∀ x y, w ![x,y] = ciiPairR i j b x y := by
  apply cii_native_of_skew 0 (ciiSkewUnit i j b) (by simp) (ciiSkewUnit_skew ..) _ (cii_action_pair i j b); intro x y; simp [ciiPairR]
lemma cii_left_native (a : ℍ) (ha : star a = -a) : ∃ w ∈ K_CII1 q, ∀ x y, w ![x,y] = ciiSumL a x y := by
  apply cii_native_of_skew a 0 ha (by simp) _ (fun x y => by simp [cii_action_raw]); intro x y
  unfold ciiSumL; rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; rw [ciiG_left_adj,ha,neg_mul,ciiG_neg]
theorem cii_quadratic_native (w : Alt (Fin q × Fin 4) 2) (hw : w ∈ K_CII1 q) : ∃ (a : ℍ) (B : Matrix (Fin q) (Fin q) ℍ), star a = -a ∧ star B = -B ∧ ∀ x y, w ![x,y] = ciiSumL a x y + (∑ j, ∑ i, ciiPairR i j (B i j) x y)/2 := by
  obtain ⟨a,B,ha,hB,h⟩ := (cii_mem_iff_action _).1 hw
  refine ⟨a,B,ha,hB,?_⟩; intro x y; rw [h,cii_action_raw,cii_pair_sum _ hB]; ring
end CartanClassicalInstantonSymbols
