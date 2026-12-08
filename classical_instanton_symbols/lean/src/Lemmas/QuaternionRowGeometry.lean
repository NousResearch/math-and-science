import Lemmas.QuaternionRowNormalize
namespace CartanClassicalInstantonSymbols
open scoped Quaternion Matrix
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
noncomputable def rowPack (n : Type*) : (n × Fin 4 → ℝ) ≃ₗ[ℝ] (n → ℍ) where
  toFun x i := ⟨x (i,0), x (i,1), x (i,2), x (i,3)⟩
  invFun z i := ![(z i.1).re, (z i.1).imI, (z i.1).imJ, (z i.1).imK] i.2
  left_inv x := by funext ⟨i,k⟩; fin_cases k <;> rfl
  right_inv z := by funext i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
noncomputable def rowRight (U : Matrix n n ℍ) (hU : U ∈ unitary (Matrix n n ℍ)) : (n → ℍ) ≃ₗ[ℝ] (n → ℍ) where
  toFun z := z ᵥ* U
  invFun z := z ᵥ* star U
  left_inv z := by dsimp only; rw [vecMul_vecMul, (Unitary.mem_iff.mp hU).2, vecMul_one]
  right_inv z := by dsimp only; rw [vecMul_vecMul, (Unitary.mem_iff.mp hU).1, vecMul_one]
  map_add' := add_vecMul U
  map_smul' c z := smul_vecMul c z U
noncomputable def rowIso (U : Matrix n n ℍ) (hU : U ∈ unitary (Matrix n n ℍ)) := (rowPack n).trans ((rowRight U hU).trans (rowPack n).symm)
omit [DecidableEq n] in
private theorem row_dot (x y : n × Fin 4 → ℝ) : dotProduct x y = (dotProduct (rowPack n x) (star (rowPack n y))).re := by
  unfold dotProduct
  change _ = (QuaternionAlgebra.reₗ (-1:ℝ) 0 (-1)) _
  rw [map_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro i _
  rw [Fin.sum_univ_four]
  change _ = ((rowPack n x i) * star (rowPack n y i)).re
  simp [rowPack]
private theorem rowDotRight (x y : n → ℍ) (U : Matrix n n ℍ) (hU : U ∈ unitary (Matrix n n ℍ)) : dotProduct (x ᵥ* U) (star (y ᵥ* U)) = dotProduct x (star y) := by
  rw [star_vecMul, dotProduct_mulVec, vecMul_vecMul, ← Matrix.star_eq_conjTranspose, (Unitary.mem_iff.mp hU).2, vecMul_one]
theorem rowIso_dot (U : Matrix n n ℍ) (hU : U ∈ unitary (Matrix n n ℍ)) (x y : n × Fin 4 → ℝ) : dotProduct (rowIso U hU x) (rowIso U hU y) = dotProduct x y := by
  rw [row_dot, row_dot x y]
  simp only [rowIso, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact congrArg QuaternionAlgebra.re (rowDotRight _ _ U hU)
theorem rowIso_pack (U : Matrix n n ℍ) (hU : U ∈ unitary (Matrix n n ℍ)) (x : n × Fin 4 → ℝ) : rowPack n (rowIso U hU x) = rowPack n x ᵥ* U := (rowPack n).apply_symm_apply _
theorem rowIso_symm_pack (U : Matrix n n ℍ) (hU : U ∈ unitary (Matrix n n ℍ)) (x : n × Fin 4 → ℝ) : rowPack n ((rowIso U hU).symm x) = rowPack n x ᵥ* star U := (rowPack n).apply_symm_apply _
theorem rowIso_normalize (j : n) (x : n × Fin 4 → ℝ) (hx : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∃ (U : Matrix n n ℍ) (hU : U ∈ unitary (Matrix n n ℍ)), rowIso U hU x = r • Pi.single (j,0) 1 := by
  have hz : rowPack n x ≠ 0 := fun h => hx ((rowPack n).injective (h.trans (map_zero _).symm))
  obtain ⟨r, hr, U, hU, h⟩ := quaternion_row_normalize j _ hz
  refine ⟨r, hr, U, hU, (rowPack n).injective ?_⟩
  rw [rowIso_pack, h]
  funext i
  by_cases hij : i = j
  · subst i; apply Quaternion.ext <;> simp [rowPack, Pi.single_apply]
  · apply Quaternion.ext <;> simp [rowPack, Pi.single_apply, hij]
end CartanClassicalInstantonSymbols
