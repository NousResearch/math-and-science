import Mathlib

namespace Spin10InstantonComplex

noncomputable section

/-!
# The Exceptional $(\mathrm{Spin}(10) \cdot \mathrm{U}(1))$-Instanton Elliptic Symbol Complex on $\Delta_+ \cong \mathbb{C}^{16} \cong \mathbb{R}^{32}$

Companion to the $F_4$-instanton complex on $E_6/F_4$ ($\mathbb{R}^{26}$) and the
$(E_6 \cdot \mathrm{U}(1))$-instanton complex on $E_7/(E_6 \cdot \mathrm{U}(1))$ ($\mathbb{C}^{27} \cong \mathbb{R}^{54}$):
consider the compact exceptional Hermitian symmetric space $E_6 / (\mathrm{Spin}(10) \cdot \mathrm{U}(1))$
with real isotropy representation $V = \Delta_+(\mathrm{Spin}(10)) \cong \mathbb{C}^{16} \cong \mathbb{R}^{32}$
(the Cartan pure-spinor half-spinor representation).

Using the 16 even-parity 5-bit basis states of $\Delta_+ \subset \mathbb{C}^{32}$, the 10 Hermitian
Clifford generators $\gamma_0, \dots, \gamma_9$ yield 45 mutually orthogonal real skew-symmetric
$\{-1, 0, +1\}$ matrices $\gamma_i \gamma_j$ ($0 \le i < j < 10$) spanning $\mathfrak{spin}(10) \subset \mathfrak{so}(32)$.
Adjoining the complex structure $J = i I_{16}$ gives the 46-dimensional full isotropy algebra
$\mathfrak{g} = \mathfrak{spin}(10) \oplus \mathfrak{u}(1) \subset \mathfrak{so}(32)$.

Quotienting $\Lambda^\bullet(V^*)$ by the exterior ideal $\langle \mathfrak{g} \rangle$ gives:
$$0 \longrightarrow \mathbf{1} \xrightarrow{d_0(\xi)} \mathbf{32} \xrightarrow{d_1(\xi)}
  \mathbf{450} \xrightarrow{d_2(\xi)} \mathbf{3520},$$
with total palindromic real bundle rank $8{,}006 \ll 32{,}768 = 2^{15}$ (the half-spinor threshold).
-/

/-- The 16 even-parity 5-bit indices in `{0, ..., 31}` parametrizing the chiral half-spinor basis of $\Delta_+ = \mathbb{C}^{16}$. -/
def popcount5 (n : ℕ) : ℕ :=
  (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2) + ((n / 16) % 2)

/-- Map `Fin 16` bijectively to the 16 even-parity 5-bit integers `b < 32` by appending the parity bit to a 4-bit index `u`. -/
def evenBit5 (u : Fin 16) : ℕ :=
  let v := u.val
  let p := (v % 2 + (v / 2) % 2 + (v / 4) % 2 + (v / 8) % 2) % 2
  2 * v + p

/-- Extract the 4-bit half-spinor index `Fin 16` from an even-parity 5-bit integer `b < 32`. -/
def evenIdx16 (b : ℕ) : Fin 16 := ⟨(b / 2) % 16, Nat.mod_lt _ (by decide)⟩

/-- Apply the $m$-th Hermitian Clifford generator $\gamma_m$ ($m \in \mathrm{Fin}\ 10$) to a 5-bit basis state `b`:
    returns `(b_new, is_imag, sign)` where $\gamma_m |b\rangle = \mathrm{sign} \cdot i^{\mathrm{is\_imag}} |b_{\mathrm{new}}\rangle$. -/
def applyGamma (m : Fin 10) (b : ℕ) : ℕ × Bool × Int :=
  let k := m.val / 2
  let mask := (1 <<< k) - 1
  let sgn : Int := if popcount5 (b &&& mask) % 2 = 1 then -1 else 1
  let bNew := b ^^^ (1 <<< k)
  if m.val % 2 = 0 then
    (bNew, false, sgn)
  else
    let bitK := (b >>> k) &&& 1
    (bNew, true, if bitK = 1 then -sgn else sgn)

/-- Multiply two signed basis phases `(im1, s1)` and `(im2, s2)` representing $s_1 i^{\mathrm{im}_1} \cdot s_2 i^{\mathrm{im}_2}$. -/
def mulPhase (im1 : Bool) (s1 : Int) (im2 : Bool) (s2 : Int) : Bool × Int :=
  if im1 && im2 then (false, -(s1 * s2))
  else (xor im1 im2, s1 * s2)

/-- Exact real matrix entry `(r, c) ∈ Fin 32 × Fin 32` of the realified skew-Hermitian operator
    $\gamma_i \gamma_j$ on $\mathbb{C}^{16} \cong \mathbb{R}^{32}$ (real block `0..15`, imaginary block `16..31`). -/
def spin10Entry (i j : Fin 10) (r c : Fin 32) : ℝ :=
  let c0 : Fin 16 := ⟨c.val % 16, Nat.mod_lt _ (by decide)⟩
  let r0 : Fin 16 := ⟨r.val % 16, Nat.mod_lt _ (by decide)⟩
  let colB := evenBit5 c0
  let (b1, im1, s1) := applyGamma j colB
  let (b2, im2, s2) := applyGamma i b1
  let (im, s) := mulPhase im1 s1 im2 s2
  if evenIdx16 b2 = r0 then
    if !im then
      if (r.val < 16) = (c.val < 16) then (s : ℝ) else 0
    else
      if !(r.val < 16) && (c.val < 16) then (s : ℝ)
      else if (r.val < 16) && !(c.val < 16) then -(s : ℝ)
      else 0
  else 0

/-- Exact real matrix entry of the complex structure $J = i I_{16}$ on $\mathbb{C}^{16} \cong \mathbb{R}^{32}$. -/
def kahlerEntry (r c : Fin 32) : ℝ :=
  if r.val % 16 = c.val % 16 then
    if !(r.val < 16) && (c.val < 16) then 1
    else if (r.val < 16) && !(c.val < 16) then -1
    else 0
  else 0

abbrev V := EuclideanSpace ℝ (Fin 32)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 32 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)

noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω :=
    (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t =>
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) *
          ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]

noncomputable def spin10Form (i j : Fin 10) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => spin10Entry i j (t.1 0) (t.1 1)

noncomputable def kahlerForm : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => kahlerEntry (t.1 0) (t.1 1)

/-- The 45-dimensional compact Lie algebra $\mathfrak{spin}(10) \subset \mathfrak{so}(32)$. -/
noncomputable def spin10Subspace : Submodule ℝ (Form 2) :=
  Submodule.span ℝ { ω : Form 2 | ∃ (i j : Fin 10), i < j ∧ ω = spin10Form i j }

/-- The 46-dimensional full isotropy algebra $\mathfrak{spin}(10) \oplus \mathfrak{u}(1) \subset \mathfrak{so}(32)$
    of the compact exceptional Hermitian symmetric space $E_6 / (\mathrm{Spin}(10) \cdot \mathrm{U}(1))$. -/
noncomputable def spin10u1Subspace : Submodule ℝ (Form 2) :=
  spin10Subspace ⊔ Submodule.span ℝ {kahlerForm}

noncomputable def Q2 : Submodule ℝ (Form 2) := spin10u1Subspaceᗮ

noncomputable def W3_spin10 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ spin10Subspace ∧ η = wedge1 ξ ω }

noncomputable def W3 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ spin10u1Subspace ∧ η = wedge1 ξ ω }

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
  ∀ u v : Q3, ∃ p : MvPolynomial (Fin 32) ℝ,
    p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p

/-- Main theorem: The Exceptional $(\mathrm{Spin}(10) \cdot \mathrm{U}(1))$-Instanton Elliptic Symbol Complex
    on the chiral half-spinor representation $\Delta_+ \cong \mathbb{C}^{16} \cong \mathbb{R}^{32}$. -/
theorem main_theorem :
    Module.finrank ℝ spin10Subspace = 45 ∧
    Module.finrank ℝ spin10u1Subspace = 46 ∧
    Module.finrank ℝ Q2 = 450 ∧
    W3_spin10 = W3 ∧
    Module.finrank ℝ W3 = 1440 ∧
    Module.finrank ℝ Q3 = 3520 ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2),
      ω ∈ (LinearMap.range (d1 ξ))ᗮ →
      c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω) ∧
    (∃ (deg : ℕ) (D3 : V → Q3 →ₗ[ℝ] Q3),
      deg ≤ 30 ∧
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

end Spin10InstantonComplex
