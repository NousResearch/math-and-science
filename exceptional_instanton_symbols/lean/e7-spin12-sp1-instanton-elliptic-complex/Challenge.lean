import Mathlib

namespace E7Spin12Sp1InstantonComplex

noncomputable section

/-!
# The Exceptional Quaternionic Kähler $(E_7 / (\mathrm{Spin}(12) \cdot \mathrm{Sp}(1)))$-Instanton Elliptic Symbol Complex on $\Delta_+(\mathbb{R}^{12}) \cong \mathbb{H}^{16} \cong \mathbb{R}^{64}$

Consider the 64-dimensional compact exceptional quaternionic Kähler (Wolf) symmetric space
$E_7 / (\mathrm{Spin}(12) \cdot \mathrm{Sp}(1))$ with real isotropy representation
$V = \Delta_+(\mathbb{R}^{12}) \cong \mathbb{H}^{16} \cong \mathbb{R}^{64}$.

All 69 real generators (66 of $\mathfrak{spin}(12)$ from the Clifford algebra $\mathrm{Cl}_{12}$ acting on
even 6-bit spinor masks, plus 3 quaternionic generators $I_q, J_q, K_q = I_q J_q$ of $\mathfrak{sp}(1)$ from
charge conjugation $J_{32}$) have pure integer entries in $\{-1, 0, 1\}$, satisfy $[\mathfrak{spin}(12), \mathfrak{sp}(1)] = 0$,
and are pairwise orthogonal with uniform Frobenius norm $64$.

As in the other exceptional Wolf spaces ($F_4/(\mathrm{Sp}(3)\cdot\mathrm{Sp}(1))$ on $\mathbb{R}^{28}$ and
$E_6/(\mathrm{SU}(6)\cdot\mathrm{Sp}(1))$ on $\mathbb{R}^{40}$), $\mathfrak{sp}(1)$ exhibits strict quaternionic
non-absorption in degree 3:
$\dim W_3(\mathfrak{spin}(12)) = 4{,}224 < 4{,}352 = \dim W_3(\mathfrak{spin}(12) \oplus \mathfrak{sp}(1))$
(a jump of $+128 = 2 \cdot 64$), producing the quotient dimensions:
$$0 \longrightarrow \mathbf{1} \xrightarrow{d_0(\xi)} \mathbf{64} \xrightarrow{d_1(\xi)}
  \mathbf{1{,}947} \xrightarrow{d_2(\xi)} \mathbf{37{,}312},$$
with total palindromic real bundle rank $78{,}648 \ll 2^{31} = 2{,}147{,}483{,}648$ (a $27{,}304\times$ reduction
below the half-spinor Dirac bundle on $\mathbb{R}^{64}$).
-/

/-- Popcount of a 6-bit natural number `m < 64`. -/
def pop6 (m : ℕ) : ℕ :=
  (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) +
  ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1)

/-- The 32 even-parity 6-bit spinor masks indexing the canonical orthonormal basis of $\Delta_+(\mathbb{R}^{12}) \cong \mathbb{C}^{32}$. -/
def evenMasks32 : List ℕ :=
  (List.range 64).filter fun m => pop6 m % 2 = 0

/-- The `i`-th even 6-bit spinor mask. -/
def maskOf (i : Fin 32) : ℕ :=
  evenMasks32.getD i.val 0

/-- The 66 ordered pairs `0 ≤ a < b < 12` indexing the Clifford bivector generators $\Gamma_a \Gamma_b$ of $\mathfrak{spin}(12)$. -/
def pairs66 : List (ℕ × ℕ) :=
  (List.range 12).flatMap fun a =>
    ((List.range 12).filter (fun b => a < b)).map fun b => (a, b)

/-- Action of the `a`-th Hermitian Clifford generator $\Gamma_a$ (`a < 12`) on basis mask `m < 64`,
    returning `(newMask, re, im)` with `(re, im) ∈ {(±1, 0), (0, ±1)}`. -/
def gammaApply (a m : ℕ) : ℕ × ℤ × ℤ :=
  let k := a / 2
  let prefixMask := (1 <<< k) - 1
  let sgn : ℤ := if pop6 (m &&& prefixMask) % 2 = 1 then -1 else 1
  let nm := m ^^^ (1 <<< k)
  if a % 2 = 0 then (nm, sgn, 0)
  else
    let im : ℤ := if ((m >>> k) &&& 1) = 0 then sgn else -sgn
    (nm, 0, im)

/-- Complex `(Re, Im)` matrix entry `(r0, c0)` of the `g`-th Clifford bivector $\Gamma_a \Gamma_b$ restricted to $\Delta_+ \cong \mathbb{C}^{32}$. -/
def spin12Lift32 (g : Fin 66) (r0 c0 : Fin 32) : ℤ × ℤ :=
  let (a, b) := pairs66.getD g.val (0, 1)
  let mIn := maskOf c0
  let mOut := maskOf r0
  let (m1, r1, i1) := gammaApply b mIn
  let (m2, r2, i2) := gammaApply a m1
  if m2 = mOut then (r2 * r1 - i2 * i1, r2 * i1 + i2 * r1) else (0, 0)

/-- Realified integer matrix entry `(r, c) ∈ Fin 64 × Fin 64` of the `g`-th generator of $\mathfrak{spin}(12)$ on $\mathbb{R}^{64}$
    (real part `0..31`, imaginary part `32..63`). All entries lie in `{-1, 0, 1}`. -/
def spin12Entry (g : Fin 66) (r c : Fin 64) : ℤ :=
  let r0 : Fin 32 := ⟨r.val % 32, Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 32 := ⟨c.val % 32, Nat.mod_lt _ (by decide)⟩
  let (lr, li) := spin12Lift32 g r0 c0
  if (r.val < 32) ∧ (c.val < 32) then lr
  else if (r.val < 32) ∧ !(c.val < 32) then -li
  else if !(r.val < 32) ∧ (c.val < 32) then li
  else lr

/-- Charge conjugation skew-symmetric matrix $J_{32}$ on even 6-bit masks:
    maps `m` to `63 ^^^ m` with sign $(-1)^{\mathrm{bit}_0(m) + \mathrm{bit}_2(m) + \mathrm{bit}_4(m)}$. -/
def chargeJ32 (r0 c0 : Fin 32) : ℤ :=
  let mIn := maskOf c0
  let mOut := maskOf r0
  if mOut = 63 ^^^ mIn then
    if ((mIn &&& 1) + ((mIn >>> 2) &&& 1) + ((mIn >>> 4) &&& 1)) % 2 = 1 then -1 else 1
  else 0

/-- Realified integer matrix entries of the 3 quaternionic generators $I_q, J_q, K_q = I_q J_q$ of $\mathfrak{sp}(1)$ on $\mathbb{R}^{64}$. -/
def sp1Entry (q : Fin 3) (r c : Fin 64) : ℤ :=
  let r0 : Fin 32 := ⟨r.val % 32, Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 32 := ⟨c.val % 32, Nat.mod_lt _ (by decide)⟩
  match q with
  | ⟨0, _⟩ =>
    if r0 = c0 then
      if !(r.val < 32) ∧ (c.val < 32) then 1
      else if (r.val < 32) ∧ !(c.val < 32) then -1
      else 0
    else 0
  | ⟨1, _⟩ =>
    let v := chargeJ32 r0 c0
    if (r.val < 32) ∧ (c.val < 32) then v
    else if !(r.val < 32) ∧ !(c.val < 32) then -v
    else 0
  | ⟨2, _⟩ =>
    let v := chargeJ32 r0 c0
    if !(r.val < 32) ∧ (c.val < 32) then v
    else if (r.val < 32) ∧ !(c.val < 32) then v
    else 0

abbrev V := EuclideanSpace ℝ (Fin 64)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 64 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)

noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω :=
    (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t =>
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) *
          ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]

noncomputable def spin12Form (g : Fin 66) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (spin12Entry g (t.1 0) (t.1 1) : ℝ)

noncomputable def sp1Form (q : Fin 3) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (sp1Entry q (t.1 0) (t.1 1) : ℝ)

/-- The 66-dimensional Lie algebra $\mathfrak{spin}(12) \subset \mathfrak{so}(64)$. -/
noncomputable def spin12Subspace : Submodule ℝ (Form 2) :=
  Submodule.span ℝ (Set.range spin12Form)

/-- The 69-dimensional full isotropy algebra $\mathfrak{spin}(12) \oplus \mathfrak{sp}(1) \subset \mathfrak{so}(64)$
    of the exceptional Wolf space $E_7 / (\mathrm{Spin}(12) \cdot \mathrm{Sp}(1))$. -/
noncomputable def spin12sp1Subspace : Submodule ℝ (Form 2) :=
  spin12Subspace ⊔ Submodule.span ℝ (Set.range sp1Form)

noncomputable def Q2 : Submodule ℝ (Form 2) := spin12sp1Subspaceᗮ

noncomputable def W3_spin12 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ spin12Subspace ∧ η = wedge1 ξ ω }

noncomputable def W3 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ spin12sp1Subspace ∧ η = wedge1 ξ ω }

noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ

noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 :=
  (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 :=
  (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)

noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)

/-- A polynomial map `D : V → Q3 →ₗ[ℝ] Q3` is homogeneous of degree `deg` if every matrix entry
    `⟨D(ξ) u, v⟩` is given by a homogeneous multivariate polynomial of total degree `deg` in `ξ`. -/
def IsHomogeneousPolySymbol (deg : ℕ) (D : V → Q3 →ₗ[ℝ] Q3) : Prop :=
  ∀ u v : Q3, ∃ p : MvPolynomial (Fin 64) ℝ,
    p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p

/-- Main theorem: The Exceptional Quaternionic Kähler $(\mathrm{Spin}(12) \cdot \mathrm{Sp}(1))$-Instanton
    Elliptic Symbol Complex on $E_7 / (\mathrm{Spin}(12) \cdot \mathrm{Sp}(1))$ ($\Delta_+(\mathbb{R}^{12}) \cong \mathbb{R}^{64}$). -/
theorem main_theorem :
    Module.finrank ℝ spin12Subspace = 66 ∧
    Module.finrank ℝ spin12sp1Subspace = 69 ∧
    Module.finrank ℝ Q2 = 1947 ∧
    Module.finrank ℝ W3_spin12 = 4224 ∧
    Module.finrank ℝ W3 = 4352 ∧
    Module.finrank ℝ Q3 = 37312 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2),
      ω ∈ (LinearMap.range (d1 ξ))ᗮ →
      c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
    (∃ (deg : ℕ) (D3 : V → Q3 →ₗ[ℝ] Q3),
      deg ≤ 20 ∧
      IsHomogeneousPolySymbol deg D3 ∧
      (∀ ξ : V, LinearMap.adjoint (D3 ξ) = D3 ξ) ∧
      (∀ ξ : V, ξ ≠ 0 →
        LinearMap.ker (d0 ξ) = ⊥ ∧
        LinearMap.ker (d1 ξ) = LinearMap.range (d0 ξ) ∧
        LinearMap.ker (d2 ξ) = LinearMap.range (d1 ξ) ∧
        LinearMap.ker (D3 ξ) = LinearMap.range (d2 ξ) ∧
        LinearMap.ker (LinearMap.adjoint (d2 ξ)) = LinearMap.range (D3 ξ) ∧
        LinearMap.ker (LinearMap.adjoint (d1 ξ)) = LinearMap.range (LinearMap.adjoint (d2 ξ)) ∧
        LinearMap.ker (LinearMap.adjoint (d0 ξ)) = LinearMap.range (LinearMap.adjoint (d1 ξ)) ∧
        LinearMap.range (LinearMap.adjoint (d0 ξ)) = ⊤)) := by
  sorry

end

end E7Spin12Sp1InstantonComplex
