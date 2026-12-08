import Lemmas.SingletonShuffle
import Lemmas.PairShuffle
namespace CartanClassicalInstantonSymbols
noncomputable section
noncomputable def bdiMixed (q : ℕ) : (Sym2 (Fin q) → ℝ) →ₗ[ℝ] Alt (Fin 2 × Fin q) 2 :=
  ∑ i : Fin q, ∑ j : Fin q, (LinearMap.proj (R := ℝ) (φ := fun _ : Sym2 (Fin q) => ℝ) (Sym2.mk i j)).smulRight (wedge1 (Pi.single (0,i) (1:ℝ)) (covec (Pi.single (1,j) 1)))
variable {q : ℕ}
private abbrev E (r : Fin 2) (i : Fin q) : Fin 2 × Fin q → ℝ := Pi.single (r,i) 1
private abbrev P (a b : Fin 2 × Fin q → ℝ) := wedge1 a (covec b)
private abbrev O (i j : Fin q) := P (E 0 i) (E 0 j) + P (E 1 i) (E 1 j)
private abbrev X (i j : Fin q) := P (E 0 i) (E 1 j)
private def colT (i j : Fin q) : (Fin 2 × Fin q → ℝ) →ₗ[ℝ] (Fin 2 × Fin q → ℝ) where
  toFun x t := (if t.2 = j then x (t.1,i) else 0) - (if t.2 = i then x (t.1,j) else 0)
  map_add' x y := by ext t; dsimp; split_ifs <;> ring
  map_smul' c x := by ext t; dsimp; split_ifs <;> ring
private theorem colT_dot (i j : Fin q) (u v : Fin 2 × Fin q → ℝ) :
  dotProduct (colT i j u) v = ∑ r : Fin 2, (u (r,i)*v (r,j)-u (r,j)*v (r,i)) := by
  simp [dotProduct, Fintype.sum_prod_type, colT, sub_mul, Finset.sum_sub_distrib, ite_mul]
private theorem Omem (i j : Fin q) : O i j ∈ K_BDI2 q := by
  classical
  have hs (u v) : dotProduct (colT i j u) v = -dotProduct u (colT i j v) := by
    rw [dotProduct_comm u, colT_dot, colT_dot, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro r _; ring
  apply Submodule.subset_span
  refine ⟨colT i j, hs, ?_, 0, Matrix.single j i 1 - Matrix.single i j 1, by simp, ?_, ?_⟩
  · ext v
    change (P (E 0 i) (E 0 j)) v + (P (E 1 i) (E 1 j)) v = dotProduct (colT i j (v 0)) (v 1)
    simp [P,E, wedge_pair_apply, single_dotProduct, colT_dot, Fin.sum_univ_two]; ring
  · simp [Matrix.transpose_sub, Matrix.transpose_single, neg_sub]
  · intro X r t
    simp [colT, Matrix.single_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, ite_and, eq_comm]
theorem wedge_triple_apply {ι : Type*} [Fintype ι] (a b c : ι → ℝ) (v : Fin 3 → ι → ℝ) :
  wedge1 a (wedge1 b (covec c)) v = dotProduct a (v 0) * (dotProduct b (v 1) * dotProduct c (v 2) - dotProduct b (v 2) * dotProduct c (v 1)) - dotProduct a (v 1) * (dotProduct b (v 0) * dotProduct c (v 2) - dotProduct b (v 2) * dotProduct c (v 0)) + dotProduct a (v 2) * (dotProduct b (v 0) * dotProduct c (v 1) - dotProduct b (v 1) * dotProduct c (v 0)) := by
  rw [wedge_insert_apply, Fin.sum_univ_three]
  simp only [wedge_pair_apply, Function.comp_apply]
  change (-1:ℝ)^0 * _ * (dotProduct b (v 1) * dotProduct c (v 2) - dotProduct b (v 2) * dotProduct c (v 1)) + ((-1:ℝ)^1 * _ * (dotProduct b (v 0) * dotProduct c (v 2) - dotProduct b (v 2) * dotProduct c (v 0))) + (-1:ℝ)^2 * _ * (dotProduct b (v 0) * dotProduct c (v 1) - dotProduct b (v 1) * dotProduct c (v 0)) = _
  ring
noncomputable def wedgeLeft {ι : Type*} [Fintype ι] {k : ℕ} (ω : Alt ι k) : (ι → ℝ) →ₗ[ℝ] Alt ι (k+1) where
  toFun ξ := wedge1 ξ ω
  map_add' x y := by
    ext v
    simp only [wedge_insert_apply, add_apply, add_dotProduct, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r x := by
    ext v
    simp only [wedge_insert_apply, smul_apply, smul_dotProduct, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
private theorem symCycle (i j : Fin q) (ξ : Fin 2 × Fin q → ℝ) : wedge1 ξ (X i j + X j i) ∈ I3 (K_BDI2 q) := by
  classical
  let S := I3 (K_BDI2 q)
  have wO (a : Fin 2 × Fin q → ℝ) (t l : Fin q) : wedge1 a (O t l) ∈ S := Submodule.subset_span ⟨a, O t l, Omem t l, rfl⟩
  have h (z : Fin 2 × Fin q) : wedge1 (Pi.single z 1) (X i j + X j i) ∈ S := by
    rcases z with ⟨r,k⟩
    fin_cases r
    · have he : wedge1 (E 0 k) (X i j + X j i) = wedge1 (E 1 j) (O k i) + wedge1 (E 1 i) (O k j) := by
        ext v
        simp only [X,O,P,map_add,add_apply,wedge_triple_apply]; ring
      change wedge1 (E 0 k) _ ∈ S
      rw [he]
      exact S.add_mem (wO _ _ _) (wO _ _ _)
    · have he : wedge1 (E 1 k) (X i j + X j i) = -(wedge1 (E 0 j) (O k i) + wedge1 (E 0 i) (O k j)) := by
        ext v
        simp only [X,O,P,map_add,add_apply,neg_apply,wedge_triple_apply]; ring
      change wedge1 (E 1 k) _ ∈ S
      rw [he]
      exact S.neg_mem (S.add_mem (wO _ _ _) (wO _ _ _))
  change wedgeLeft (X i j + X j i) ξ ∈ S
  rw [pi_eq_sum_univ' ξ, map_sum]
  exact S.sum_mem (fun z _ => by rw [map_smul]; exact S.smul_mem _ (h z))
theorem bdi_mixed_cycles (q : ℕ) (ξ : Fin 2 × Fin q → ℝ) (M : Sym2 (Fin q) → ℝ) : wedge1 ξ (bdiMixed q M) ∈ I3 (K_BDI2 q) := by
  classical
  have h : (∑ i : Fin q, ∑ j : Fin q, M (Sym2.mk i j) • X j i) = ∑ i : Fin q, ∑ j : Fin q, M (Sym2.mk i j) • X i j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    rw [@Sym2.eq_swap _ j i]
  have hs : (∑ i : Fin q, ∑ j : Fin q, M (Sym2.mk i j) • (X i j + X j i)) = (2:ℝ) • bdiMixed q M := by
    simp only [smul_add, Finset.sum_add_distrib, h, bdiMixed, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, two_smul ℝ]
  apply ((I3 (K_BDI2 q)).smul_mem_iff (show (2:ℝ) ≠ 0 by norm_num)).mp
  rw [← map_smul, ← hs, map_sum]
  apply Submodule.sum_mem; intro i _
  rw [map_sum]; apply Submodule.sum_mem; intro j _
  rw [map_smul]; exact (I3 (K_BDI2 q)).smul_mem _ (symCycle i j ξ)
end
end CartanClassicalInstantonSymbols
