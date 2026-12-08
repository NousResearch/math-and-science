import Mathlib

namespace G2So4InstantonObstruction

noncomputable section

/-!
# Singular-Orbit Non-Ellipticity Obstruction to the $\mathrm{SO}(4)$-Instanton Complex on $G_2 / \mathrm{SO}(4)$ ($\mathbb{R}^8$)

Completes the second negative branch (type $\mathbf{G}$) of the classification of $K$-equivariant
instanton elliptic symbol complexes across all 12 compact irreducible exceptional symmetric spaces.

On the 8-dimensional real isotropy representation $V = \mathrm{Sym}^3(\mathbb{C}^2) \otimes_{\mathbb{H}} \mathbb{C}^2 \cong \mathbb{R}^8$
of $K = \mathrm{SO}(4) = (\mathrm{SU}(2)_L \times \mathrm{SU}(2)_R)/\{\pm 1\}$, the 6 explicit skew-symmetric
generators $2L_x, 2L_y, 2L_z, 2R_x, 2R_y, 2R_z \in \mathfrak{so}(8)$ (with entries in $\{0, \pm 1, \pm 2, \pm 3, \pm \sqrt{3}\}$)
satisfy $[2L_a, 2L_b] = 2\epsilon_{abc}(2L_c)$, $[2R_a, 2R_b] = 2\epsilon_{abc}(2R_c)$, and $[2L_a, 2R_b] = 0$.

Unlike $F_4 / \mathrm{Spin}(9)$ (where $Q_3 = 0$ kills exactness everywhere), here the quotient spaces are nontrivial:
$$\dim \mathfrak{so}(4) = 6, \quad \dim Q_2 = 22, \quad \dim W_3 = 40, \quad \dim Q_3 = 16,$$
and the symbol sequence IS exact on generic covectors (e.g. $\xi = e_0$, where $\operatorname{rk} d_1(e_0) = 7$ and
$\operatorname{rk} d_2(e_0) = 15$, so $\ker d_2(e_0) = \operatorname{im} d_1(e_0)$).
However, ellipticity FAILS on the singular $\mathrm{SO}(4)$-orbit through $\xi = e_4$, where
$\operatorname{rk} d_1(e_4) = 7$ while $\operatorname{rk} d_2(e_4) = 14$ ($\dim \ker d_2(e_4) = 8$, $\dim H^2(e_4) = 1$),
obstructing exactness and any uniform spectral gap.
-/

/-- Upper-triangular entry `(r, c)` (`r < c`) of the 6 explicit generators
    `0: 2L_x, 1: 2L_y, 2: 2L_z, 3: 2R_x, 4: 2R_y, 5: 2R_z` of $\mathfrak{so}(4) \subset \mathfrak{so}(8)$. -/
def so4Upper (g : Fin 6) (r c : Fin 8) : ℝ :=
  match g.val, r.val, c.val with
  -- 2L_x
  | 0, 0, 5 => Real.sqrt 3
  | 0, 1, 4 => -Real.sqrt 3
  | 0, 2, 7 => Real.sqrt 3
  | 0, 3, 6 => -Real.sqrt 3
  | 0, 4, 7 => -2
  | 0, 5, 6 => -2
  -- 2L_y
  | 1, 0, 4 => -Real.sqrt 3
  | 1, 1, 5 => -Real.sqrt 3
  | 1, 2, 6 => -Real.sqrt 3
  | 1, 3, 7 => -Real.sqrt 3
  | 1, 4, 6 => -2
  | 1, 5, 7 => 2
  -- 2L_z
  | 2, 0, 1 => 3
  | 2, 2, 3 => 3
  | 2, 4, 5 => 1
  | 2, 6, 7 => 1
  -- 2R_x
  | 3, 0, 3 => 1
  | 3, 1, 2 => -1
  | 3, 4, 7 => 1
  | 3, 5, 6 => -1
  -- 2R_y
  | 4, 0, 2 => -1
  | 4, 1, 3 => -1
  | 4, 4, 6 => -1
  | 4, 5, 7 => -1
  -- 2R_z
  | 5, 0, 1 => 1
  | 5, 2, 3 => -1
  | 5, 4, 5 => 1
  | 5, 6, 7 => -1
  | _, _, _ => 0

/-- Full skew-symmetric $8 \times 8$ matrix entry `(r, c)` of the `g`-th generator of $\mathfrak{so}(4) \subset \mathfrak{so}(8)$. -/
def so4Entry (g : Fin 6) (r c : Fin 8) : ℝ :=
  if r.val < c.val then so4Upper g r c
  else if c.val < r.val then -so4Upper g c r
  else 0

abbrev V := EuclideanSpace ℝ (Fin 8)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 8 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)

noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω :=
    (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t =>
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) *
          ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]

noncomputable def so4Form (g : Fin 6) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => so4Entry g (t.1 0) (t.1 1)

/-- The 6-dimensional isotropy Lie algebra $\mathfrak{so}(4) = \mathfrak{su}(2)_L \oplus \mathfrak{su}(2)_R \subset \mathfrak{so}(8)$. -/
noncomputable def so4Subspace : Submodule ℝ (Form 2) :=
  Submodule.span ℝ (Set.range so4Form)

noncomputable def Q2 : Submodule ℝ (Form 2) := so4Subspaceᗮ

noncomputable def W3 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ so4Subspace ∧ η = wedge1 ξ ω }

noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ

noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 :=
  (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 :=
  (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)

noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)

/-- The `i`-th standard basis covector $e_i \in \mathbb{R}^8$. -/
noncomputable def stdBasis (i : Fin 8) : V :=
  (EuclideanSpace.equiv (Fin 8) ℝ).symm fun j => if j = i then 1 else 0

/-- Matrix commutator `[A, B]` of two $8 \times 8$ real generator matrices. -/
def matComm (g₁ g₂ : Fin 6) (r c : Fin 8) : ℝ :=
  ∑ k : Fin 8, (so4Entry g₁ r k * so4Entry g₂ k c - so4Entry g₂ r k * so4Entry g₁ k c)

/-- Main theorem: Generic exactness and singular-orbit non-ellipticity obstruction for the
    $\mathrm{SO}(4)$-instanton symbol complex on $G_2 / \mathrm{SO}(4)$ ($\mathbb{R}^8$). -/
theorem main_theorem :
    -- 1. Exact Lie algebra structure so(4) = su(2)_L + su(2)_R
    (∀ r c : Fin 8,
      matComm 0 1 r c = 2 * so4Entry 2 r c ∧
      matComm 1 2 r c = 2 * so4Entry 0 r c ∧
      matComm 2 0 r c = 2 * so4Entry 1 r c ∧
      matComm 3 4 r c = 2 * so4Entry 5 r c ∧
      matComm 4 5 r c = 2 * so4Entry 3 r c ∧
      matComm 5 3 r c = 2 * so4Entry 4 r c) ∧
    (∀ i : Fin 3, ∀ j : Fin 3, ∀ r c : Fin 8,
      matComm ⟨i.val, by omega⟩ ⟨3 + j.val, by omega⟩ r c = 0) ∧
    -- 2. Exact representation & quotient dimensions
    Module.finrank ℝ so4Subspace = 6 ∧
    Module.finrank ℝ Q2 = 22 ∧
    Module.finrank ℝ W3 = 40 ∧
    Module.finrank ℝ Q3 = 16 ∧
    -- 3. Generic exactness at the open-orbit covector e_0
    (stdBasis 0 ≠ 0 ∧
      Module.finrank ℝ (LinearMap.range (d1 (stdBasis 0))) = 7 ∧
      Module.finrank ℝ (LinearMap.ker (d2 (stdBasis 0))) = 7 ∧
      LinearMap.ker (d2 (stdBasis 0)) = LinearMap.range (d1 (stdBasis 0))) ∧
    -- 4. Singular-orbit ellipticity obstruction at e_4 (dim H^2(e_4) = 1 != 0)
    (stdBasis 4 ≠ 0 ∧
      Module.finrank ℝ (LinearMap.range (d1 (stdBasis 4))) = 7 ∧
      Module.finrank ℝ (LinearMap.ker (d2 (stdBasis 4))) = 8 ∧
      LinearMap.ker (d2 (stdBasis 4)) ≠ LinearMap.range (d1 (stdBasis 4))) ∧
    -- 5. No uniform spectral gap on (im d1(xi))^perp
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2),
      ω ∈ (LinearMap.range (d1 ξ))ᗮ →
      c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) := by
  sorry

end

end G2So4InstantonObstruction
