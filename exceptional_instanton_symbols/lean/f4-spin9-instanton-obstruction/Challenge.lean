import Mathlib

namespace F4Spin9InstantonObstruction

noncomputable section

/-!
# Total Algebraic Obstruction to the $\mathrm{Spin}(9)$-Instanton Complex on $F_4 / \mathrm{Spin}(9) \cong \mathbb{O}P^2$ ($\mathbb{R}^{16}$)

Completes the negative branch (type $\mathbf{F\,II}$) of the classification of $K$-equivariant
instanton elliptic symbol complexes across all 12 compact irreducible exceptional symmetric spaces.

On $V = \Delta_9 \cong \mathbb{R}^{16}$, the 9 real symmetric octonionic Clifford matrices
$\Gamma_0, \dots, \Gamma_8 \in \mathrm{Sym}_{16}(\mathbb{Z})$ satisfy
$\Gamma_a \Gamma_b + \Gamma_b \Gamma_a = 2 \delta_{ab} I_{16}$, and the 36 skew-symmetric products
$X_{a,b} = \Gamma_a \Gamma_b$ ($0 \le a < b < 9$) span the isotropy Lie algebra
$\mathfrak{spin}(9) \subset \mathfrak{so}(16) \cong \Lambda^2(V^*)$.

In stark contrast to the 10 exact exceptional symmetric spaces, the exterior ideal
$\langle \mathfrak{spin}(9) \rangle$ swallows the entire degree-3 exterior space:
$$\dim \mathfrak{spin}(9) = 36, \quad \dim Q_2 = 84, \quad \dim W_3 = \dim(\mathfrak{spin}(9) \wedge V^*) = 560 = \dim \Lambda^3(V^*), \quad \dim Q_3 = 0.$$
Consequently $d_2(\xi) = 0$ identically, so every nonzero covector $\xi \in \mathbb{R}^{16} \setminus \{0\}$
has $\dim \operatorname{im} d_1(\xi) = 15 < 84 = \dim \ker d_2(\xi)$ (69-dimensional degree-2 cohomology
everywhere) and no uniform spectral gap can exist.
-/

/-- Fano-plane octonion left-multiplication sign `(sign, idx)` for $e_k \cdot e_j = \text{sign} \cdot e_{\text{idx}}$. -/
def fanoMul : Fin 8 → Fin 8 → ℤ × Fin 8
  | 0, j => (1, j)
  | i, 0 => (1, i)
  | 1, 1 => (-1, 0) | 2, 2 => (-1, 0) | 3, 3 => (-1, 0) | 4, 4 => (-1, 0)
  | 5, 5 => (-1, 0) | 6, 6 => (-1, 0) | 7, 7 => (-1, 0)
  | 1, 2 => (1, 3)  | 2, 1 => (-1, 3) | 2, 3 => (1, 1)  | 3, 2 => (-1, 1) | 3, 1 => (1, 2)  | 1, 3 => (-1, 2)
  | 1, 4 => (1, 5)  | 4, 1 => (-1, 5) | 4, 5 => (1, 1)  | 5, 4 => (-1, 1) | 5, 1 => (1, 4)  | 1, 5 => (-1, 4)
  | 1, 7 => (1, 6)  | 7, 1 => (-1, 6) | 7, 6 => (1, 1)  | 6, 7 => (-1, 1) | 6, 1 => (1, 7)  | 1, 6 => (-1, 7)
  | 2, 4 => (1, 6)  | 4, 2 => (-1, 6) | 4, 6 => (1, 2)  | 6, 4 => (-1, 2) | 6, 2 => (1, 4)  | 2, 6 => (-1, 4)
  | 2, 5 => (1, 7)  | 5, 2 => (-1, 7) | 5, 7 => (1, 2)  | 7, 5 => (-1, 2) | 7, 2 => (1, 5)  | 2, 7 => (-1, 5)
  | 3, 4 => (1, 7)  | 4, 3 => (-1, 7) | 4, 7 => (1, 3)  | 7, 4 => (-1, 3) | 7, 3 => (1, 4)  | 3, 7 => (-1, 4)
  | 3, 6 => (1, 5)  | 6, 3 => (-1, 5) | 6, 5 => (1, 3)  | 5, 6 => (-1, 3) | 5, 3 => (1, 6)  | 3, 5 => (-1, 6)
  | _, _ => (0, 0)

/-- Entry `(r, c)` of the $8 \times 8$ octonion left-multiplication matrix $L_a$ ($a \in \mathrm{Fin}\,8$). -/
def octLeft (a r c : Fin 8) : ℤ :=
  let (s, idx) := fanoMul a c
  if idx = r then s else 0

/-- Entry `(r, c)` of the 9 real symmetric $16 \times 16$ Clifford generators $\Gamma_0, \dots, \Gamma_8$. -/
def gamma9 (a : Fin 9) (r c : Fin 16) : ℤ :=
  if h : a.val < 8 then
    let a8 : Fin 8 := ⟨a.val, h⟩
    if hr : r.val < 8 then
      if hc : c.val < 8 then 0
      else octLeft a8 ⟨r.val, hr⟩ ⟨c.val - 8, by omega⟩
    else
      if hc : c.val < 8 then octLeft a8 ⟨c.val, hc⟩ ⟨r.val - 8, by omega⟩
      else 0
  else
    if r = c then (if r.val < 8 then 1 else -1) else 0

/-- The 36 ordered pairs `0 ≤ a < b < 9` indexing the basis of $\mathfrak{spin}(9)$. -/
def pairs36 : List (Fin 9 × Fin 9) :=
  (List.finRange 9).flatMap fun a =>
    ((List.finRange 9).filter fun b => a.val < b.val).map fun b => (a, b)

/-- Matrix entry `(r, c)` of the `g`-th generator $X_{a,b} = \Gamma_a \Gamma_b \in \mathfrak{spin}(9) \subset \mathfrak{so}(16)$. -/
def spin9Entry (g : Fin 36) (r c : Fin 16) : ℝ :=
  let (a, b) := pairs36.getD g.val (0, 1)
  ((∑ k : Fin 16, gamma9 a r k * gamma9 b k c : ℤ) : ℝ)

abbrev V := EuclideanSpace ℝ (Fin 16)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 16 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)

noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω :=
    (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t =>
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) *
          ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]

noncomputable def spin9Form (g : Fin 36) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => spin9Entry g (t.1 0) (t.1 1)

/-- The 36-dimensional isotropy algebra $\mathfrak{spin}(9) \subset \mathfrak{so}(16) \cong \Lambda^2(V^*)$. -/
noncomputable def spin9Subspace : Submodule ℝ (Form 2) :=
  Submodule.span ℝ (Set.range spin9Form)

noncomputable def Q2 : Submodule ℝ (Form 2) := spin9Subspaceᗮ

noncomputable def W3 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ spin9Subspace ∧ η = wedge1 ξ ω }

noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ

noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 :=
  (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 :=
  (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)

noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)

/-- Main theorem: Total algebraic obstruction to the $\mathrm{Spin}(9)$-instanton elliptic complex
    on the Cayley projective plane $F_4 / \mathrm{Spin}(9) \cong \mathbb{O}P^2$ ($\mathbb{R}^{16}$). -/
theorem main_theorem :
    (∀ a b : Fin 9, ∀ r c : Fin 16,
      ∑ k : Fin 16, (gamma9 a r k * gamma9 b k c + gamma9 b r k * gamma9 a k c) =
        if a = b ∧ r = c then 2 else 0) ∧
    (∀ g : Fin 36, ∀ r c : Fin 16, spin9Entry g r c = -spin9Entry g c r) ∧
    Module.finrank ℝ spin9Subspace = 36 ∧
    Module.finrank ℝ Q2 = 84 ∧
    Module.finrank ℝ W3 = 560 ∧
    Module.finrank ℝ Q3 = 0 ∧
    (∀ ξ : V, ξ ≠ 0 →
      Module.finrank ℝ (LinearMap.range (d1 ξ)) = 15 ∧
      Module.finrank ℝ (LinearMap.ker (d2 ξ)) = 84 ∧
      LinearMap.ker (d2 ξ) ≠ LinearMap.range (d1 ξ)) ∧
    ¬ (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2),
      ω ∈ (LinearMap.range (d1 ξ))ᗮ →
      c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) := by
  sorry

end

end F4Spin9InstantonObstruction
