import Mathlib

namespace CartanClassicalInstantonSymbols
open scoped Quaternion Matrix
open Matrix

private theorem orbit_phase (x : ℍ) : ∃ p : ℍ, p ∈ unitary ℍ ∧ x * p = (‖x‖ : ℝ) := by
  by_cases hx : x = 0
  · subst x; exact ⟨1, (unitary _).one_mem, by simp⟩
  let p := x⁻¹ * (‖x‖ : ℍ)
  have hp : ‖p‖ = 1 := by simp [p, norm_mul, norm_inv, Quaternion.norm_coe, hx]
  refine ⟨p, Unitary.mem_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · simp [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hp]
  · simp [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hp]
  · simp [p, hx]

private theorem orbit_real {n : Type*} [Fintype n] [DecidableEq n] (j : n) (x : n → ℝ) (hx : x ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∃ O : Matrix n n ℝ, O ∈ Matrix.orthogonalGroup n ℝ ∧ x ᵥ* O = Pi.single j r := by
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 x
  let r := ‖v‖
  have hr : 0 < r := norm_pos_iff.mpr (fun h => hx (congrArg WithLp.ofLp h))
  let w : EuclideanSpace ℝ n := EuclideanSpace.single j r
  have heq : ‖v‖ = ‖w‖ := by simp [w, EuclideanSpace.single, PiLp.norm_single, r]
  let f := (Submodule.span ℝ ({v-w} : Set (EuclideanSpace ℝ n)))ᗮ.reflection
  have hf : f v = w := Submodule.reflection_sub heq
  let b := EuclideanSpace.basisFun n ℝ
  let A := LinearMap.toMatrix b.toBasis b.toBasis f.toLinearEquiv.toLinearMap
  have hA : A ∈ Matrix.orthogonalGroup n ℝ := f.toMatrix_mem_unitaryGroup b b
  refine ⟨r, hr, Aᵀ, Matrix.transpose_mem_unitaryGroup_iff.mpr hA, ?_⟩
  rw [Matrix.vecMul_transpose]
  have hc : ∀ t : EuclideanSpace ℝ n, ⇑(b.toBasis.repr t) = WithLp.ofLp t := by
    intro t; funext i; exact (b.coe_toBasis_repr_apply t i).trans (EuclideanSpace.basisFun_repr n ℝ t i)
  have hh := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis f.toLinearEquiv.toLinearMap v
  change A *ᵥ ⇑(b.toBasis.repr v) = ⇑(b.toBasis.repr (f v)) at hh
  rw [hc, hf, hc] at hh
  exact hh

private theorem orbit_diagonal {n : Type*} [Fintype n] [DecidableEq n] (p : n → ℍ) (hp : ∀ i, p i ∈ unitary ℍ) : diagonal p ∈ unitary (Matrix n n ℍ) := by
  have h : star (diagonal p) = diagonal (fun i => star (p i)) := by
    apply Matrix.ext; intro i j
    by_cases e : i = j
    · subst j; simp
    · simp [e, Ne.symm e]
  refine Unitary.mem_iff.mpr ⟨?_,?_⟩
  · rw [h, diagonal_mul_diagonal]; simpa using congrArg diagonal (funext fun i => (Unitary.mem_iff.mp (hp i)).1)
  · rw [h, diagonal_mul_diagonal]; simpa using congrArg diagonal (funext fun i => (Unitary.mem_iff.mp (hp i)).2)

private theorem orbit_map {n : Type*} [Fintype n] [DecidableEq n] (O : Matrix n n ℝ) (hO : O ∈ Matrix.orthogonalGroup n ℝ) : O.map (algebraMap ℝ ℍ) ∈ unitary (Matrix n n ℍ) := by
  let e := algebraMap ℝ ℍ
  have hs : star (O.map e) = Oᵀ.map e := by apply Matrix.ext; intro i j; change star ((O j i : ℝ) : ℍ) = ((O j i : ℝ) : ℍ); simp
  refine Unitary.mem_iff.mpr ⟨?_, ?_⟩
  · rw [hs, ← Matrix.map_mul, (Matrix.mem_orthogonalGroup_iff' n ℝ).mp hO]; exact e.mapMatrix.map_one
  · rw [hs, ← Matrix.map_mul, (Matrix.mem_orthogonalGroup_iff n ℝ).mp hO]; exact e.mapMatrix.map_one

/-- Right unitary action sends any nonzero quaternion row to a positive real coordinate. -/
theorem quaternion_row_normalize {n : Type*} [Fintype n] [DecidableEq n] (j : n) (z : n → ℍ) (hz : z ≠ 0) : ∃ r : ℝ, 0 < r ∧ ∃ U : Matrix n n ℍ, U ∈ unitary (Matrix n n ℍ) ∧ z ᵥ* U = Pi.single j (r : ℍ) := by
  choose p hp hphase using fun i => orbit_phase (z i)
  let x : n → ℝ := fun i => ‖z i‖
  have hx : x ≠ 0 := by
    intro h; apply hz; funext i; exact norm_eq_zero.mp (congrFun h i)
  obtain ⟨r, hr, O, hO, hrow⟩ := orbit_real j x hx
  let e := algebraMap ℝ ℍ
  refine ⟨r, hr, diagonal p * O.map e, (unitary _).mul_mem (orbit_diagonal p hp) (orbit_map O hO), ?_⟩
  have hd : z ᵥ* diagonal p = e ∘ x := by funext i; rw [vecMul_diagonal]; exact hphase i
  rw [← vecMul_vecMul, hd]
  funext i
  rw [← e.map_vecMul O x i, hrow]
  by_cases hi : i = j <;> simp [Pi.single_apply, hi, e]

end CartanClassicalInstantonSymbols
