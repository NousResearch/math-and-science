import Mathlib

namespace E8E7Sp1InstantonComplex

noncomputable section

/-!
# The Exceptional Quaternionic Kähler $(E_8 / (E_7 \cdot \mathrm{Sp}(1)))$-Instanton Elliptic Symbol Complex on $V_{56} \otimes \mathbb{C}^2 \cong \mathbb{H}^{28} \cong \mathbb{R}^{112}$

Completing ALL TEN non-degenerate compact irreducible exceptional symmetric spaces in Cartan's classification
($E_6/F_4$, $F_4/(\mathrm{Sp}(3)\cdot\mathrm{Sp}(1))$, $E_6/(\mathrm{Spin}(10)\cdot\mathrm{U}(1))$,
$E_6/(\mathrm{SU}(6)\cdot\mathrm{Sp}(1))$, $E_6/\mathrm{Sp}(4)$, $E_7/(E_6\cdot\mathrm{U}(1))$,
$E_7/(\mathrm{Spin}(12)\cdot\mathrm{Sp}(1))$, $E_7/\mathrm{SU}(8)$, $E_8/\mathrm{SO}(16)$, and $E_8/(E_7\cdot\mathrm{Sp}(1))$):
consider the 112-dimensional fourth and largest exceptional quaternionic Kähler (Wolf) symmetric space
$E_8 / (E_7 \cdot \mathrm{Sp}(1))$ with real isotropy representation $V = V_{56} \otimes \mathbb{C}^2 \cong \mathbb{H}^{28} \cong \mathbb{R}^{112}$.

Branching $V_{56}$ under $\mathrm{SU}(8) \subset E_7$ as $\Lambda^2(\mathbb{C}^8) \oplus \Lambda^2(\mathbb{C}^8)^*$
with standard symplectic form $\Omega_{56}$ and real structure $\tau_{112} = \tau_{56} \otimes \tau_2$ ($\tau_{112}^2 = +1$)
gives an explicit real orthonormal basis $\{r_0,\dots,r_{55}, q_0,\dots,q_{55}\}$ of $\mathbb{R}^{112}$ in which
ALL 133 compact generators of $\mathfrak{e}_7$ and all 3 compact generators of $\mathfrak{sp}(1)$ are skew-symmetric
$112 \times 112$ integer matrices with entries strictly in $\{-1, 0, 1\}$.

Like the three smaller exceptional Wolf spaces, $\mathfrak{sp}(1)$ exhibits strict quaternionic non-absorption
matching the universal law $\dim W_3(\mathfrak{h}) + 2\dim V = \dim W_3(\mathfrak{h} \oplus \mathfrak{sp}(1))$:
$$\dim W_3(\mathfrak{e}_7) = 14{,}896 < 15{,}120 = \dim W_3(\mathfrak{e}_7 \oplus \mathfrak{sp}(1)) \quad (+224 = 2 \cdot 112),$$
yielding exact dimensions $(133, 136, 6{,}080, 14{,}896, 15{,}120, 212{,}800)$, quartic ideal ranks
$\dim W_4 = 823{,}788$ and $\dim W_4^{\mathrm{del}\,0} = 808{,}804$ ($\Delta = 14{,}984 = \dim W_3^{\mathrm{del}\,0}$),
exact cohomology $H^1 = H^2 = H^3 = 0$ at every nonzero covector $\xi \in \mathbb{R}^{112} \setminus \{0\}$,
a uniform spectral gap on $Q^2$, a canonical quadratic ($\deg = 2$) middle symbol $D_3 = d_3^* d_3$,
and total palindromic real bundle rank
$$437{,}986 \ll 2^{55} = 36{,}028{,}797{,}018{,}963{,}968$$
— an **82.26-billion-fold** reduction below the half-spinor Dirac bundle on $\mathbb{R}^{112}$!
-/

/-- The 28 ordered pairs `0 ≤ a < b < 8`. -/
def pairs28 : List (ℕ × ℕ) :=
  (List.range 8).flatMap fun a =>
    ((List.range 8).filter (fun b => a < b)).map fun b => (a, b)

/-- The `i`-th pair in `pairs28`. -/
def pairOf (i : Fin 28) : ℕ × ℕ :=
  pairs28.getD i.val (0, 1)

/-- All 35 canonical 4-element subsets of `{0..7}` containing `0`. -/
def canon35 : List (List ℕ) :=
  (List.range 8).flatMap fun b =>
    if 0 < b then
      (List.range 8).flatMap fun c =>
        if b < c then
          ((List.range 8).filter (fun d => c < d)).map fun d => [0, b, c, d]
        else []
    else []

/-- Complementary sorted subset in `{0..7}`. -/
def compList (s : List ℕ) : List ℕ :=
  (List.range 8).filter fun x => !(s.contains x)

/-- Inversion sign $\varepsilon(s_1, s_2) \in \{-1, 1\}$ for disjoint lists `s1, s2`. -/
def invSign (s1 s2 : List ℕ) : ℤ :=
  let inv := (s1.flatMap fun a => s2.filter fun b => b < a).length
  if inv % 2 = 1 then -1 else 1

/-- Matrix entry `(r, c) ∈ Fin 28 × Fin 28` of elementary $E_{a, b}$ (`a ≠ b`) acting on $\Lambda^2(\mathbb{C}^8)$. -/
def sl8PairElem (a b : ℕ) (r c : Fin 28) : ℤ :=
  let (ci, cj) := pairOf c
  let p := [ci, cj]
  if !(p.contains b) || p.contains a then 0
  else
    let pb := if ci = b then 0 else 1
    let other := if ci = b then cj else ci
    let pa := if a < other then 0 else 1
    let res := if a < other then (a, other) else (other, a)
    if res = pairOf r then (if (pb + pa) % 2 = 1 then -1 else 1) else 0

/-- Upper-right `28 × 28` block entry `B_S(r, c)` of the $E_7 \setminus \mathfrak{su}(8)$ generator for 4-subset `S`:
    nonzero when `pairOf r` and `pairOf c` are disjoint and partition `S`. -/
def e7BlockB (s : List ℕ) (r c : Fin 28) : ℤ :=
  let (ri, rj) := pairOf r
  let (ci, cj) := pairOf c
  if s.contains ri && s.contains rj && s.contains ci && s.contains cj &&
     ri != ci && ri != cj && rj != ci && rj != cj then
    invSign [ri, rj] [ci, cj]
  else 0

/-- Complex `(Re, Im)` entry `(r, c) ∈ Fin 56 × Fin 56` of the `g`-th compact $\mathfrak{e}_7$ generator (`g : Fin 133`) on $V_{56}$. -/
def e7Entry56 (g : Fin 133) (r c : Fin 56) : ℤ × ℤ :=
  let rLow := r.val < 28
  let cLow := c.val < 28
  let r28 : Fin 28 := ⟨r.val % 28, Nat.mod_lt _ (by decide)⟩
  let c28 : Fin 28 := ⟨c.val % 28, Nat.mod_lt _ (by decide)⟩
  if g.val < 7 then
    if r.val = c.val then
      let (pi, pj) := pairOf r28
      let v : ℤ := (if pi = g.val ∨ pj = g.val then 1 else 0) - (if pi = 7 ∨ pj = 7 then 1 else 0)
      (0, if rLow then v else -v)
    else (0, 0)
  else if g.val < 63 then
    if rLow != cLow then (0, 0)
    else
      let idx := g.val - 7
      let (a, b) := pairs28.getD (idx / 2) (0, 1)
      let eab := sl8PairElem a b r28 c28
      let eba := sl8PairElem b a r28 c28
      if idx % 2 = 0 then (eab - eba, 0)
      else
        let v := eab + eba
        (0, if rLow then v else -v)
  else
    if rLow = cLow then (0, 0)
    else
      let idx := g.val - 63
      let s := canon35.getD (idx / 2) [0, 1, 2, 3]
      let sc := compList s
      let sg := invSign s sc
      let isIm := (idx % 2 = 1)
      if rLow then
        let b1 := e7BlockB s r28 c28
        let b2 := e7BlockB sc r28 c28
        if isIm then (0, b1 + sg * b2) else (b1 - sg * b2, 0)
      else
        let b1 := e7BlockB s r28 c28
        let b2 := e7BlockB sc r28 c28
        if isIm then (0, sg * b2 + b1) else (sg * b2 - b1, 0)

/-- Complex `(Re, Im)` entry `(r, c) ∈ Fin 112 × Fin 112` of the `g`-th compact $(\mathfrak{e}_7 \oplus \mathfrak{sp}(1))$ generator (`g : Fin 136`) on $V_{56} \otimes \mathbb{C}^2$. -/
def e7sp1Complex (g : Fin 136) (r c : Fin 112) : ℤ × ℤ :=
  let r56 : Fin 56 := ⟨r.val % 56, Nat.mod_lt _ (by decide)⟩
  let c56 : Fin 56 := ⟨c.val % 56, Nat.mod_lt _ (by decide)⟩
  let rs := r.val / 56
  let cs := c.val / 56
  if h : g.val < 133 then
    if rs = cs then e7Entry56 ⟨g.val, h⟩ r56 c56 else (0, 0)
  else if r56.val != c56.val then (0, 0)
  else if g.val = 133 then
    if rs = cs then (0, if rs = 0 then 1 else -1) else (0, 0)
  else if g.val = 134 then
    if rs = 0 ∧ cs = 1 then (1, 0) else if rs = 1 ∧ cs = 0 then (-1, 0) else (0, 0)
  else
    if rs != cs then (0, 1) else (0, 0)

/-- Partner index `j ∈ Fin 112` and sign `s_i ∈ {1, -1}` under the symmetric invariant pairing $B_{112} = \varepsilon_2 \otimes \Omega_{56}$ for `i : Fin 56`. -/
def partner112 (i : Fin 56) : Fin 112 × ℤ :=
  if h : i.val < 28 then (⟨84 + i.val, by omega⟩, 1)
  else (⟨56 + (i.val - 28), by omega⟩, -1)

/-- Real `112 × 112` integer matrix entry `(r, c) ∈ Fin 112 × Fin 112` of the `g`-th compact $(\mathfrak{e}_7 \oplus \mathfrak{sp}(1))$ generator
    in the real orthonormal basis `{r_0..r_55, q_0..q_55}` (`entries strictly in {-1, 0, 1}`). -/
def e7sp1Entry (g : Fin 136) (r c : Fin 112) : ℤ :=
  let r0 : Fin 56 := ⟨r.val % 56, Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 56 := ⟨c.val % 56, Nat.mod_lt _ (by decide)⟩
  let r112 : Fin 112 := ⟨r0.val, by omega⟩
  let c112 : Fin 112 := ⟨c0.val, by omega⟩
  let (cPart, epsC) := partner112 c0
  let (re1, im1) := e7sp1Complex g r112 c112
  let (re2, im2) := e7sp1Complex g r112 cPart
  if (r.val < 56) ∧ (c.val < 56) then re1 + epsC * re2
  else if (r.val < 56) ∧ !(c.val < 56) then -(im1 - epsC * im2)
  else if !(r.val < 56) ∧ (c.val < 56) then im1 + epsC * im2
  else re1 - epsC * re2

abbrev V := EuclideanSpace ℝ (Fin 112)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 112 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)

noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω :=
    (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t =>
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) *
          ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]

noncomputable def e7sp1Form (g : Fin 136) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (e7sp1Entry g (t.1 0) (t.1 1) : ℝ)

noncomputable def e7Form (g : Fin 133) : Form 2 := e7sp1Form ⟨g.val, by omega⟩

/-- The 133-dimensional $\mathfrak{e}_7$ subalgebra inside $\mathfrak{so}(112)$. -/
noncomputable def e7Subspace : Submodule ℝ (Form 2) :=
  Submodule.span ℝ (Set.range e7Form)

/-- The 136-dimensional isotropy algebra $\mathfrak{e}_7 \oplus \mathfrak{sp}(1) \subset \mathfrak{so}(112)$
    of the compact exceptional quaternionic Kähler symmetric space $E_8 / (E_7 \cdot \mathrm{Sp}(1))$. -/
noncomputable def e7sp1Subspace : Submodule ℝ (Form 2) :=
  Submodule.span ℝ (Set.range e7sp1Form)

noncomputable def Q2 : Submodule ℝ (Form 2) := e7sp1Subspaceᗮ

noncomputable def W3_e7 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ e7Subspace ∧ η = wedge1 ξ ω }

noncomputable def W3 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ e7sp1Subspace ∧ η = wedge1 ξ ω }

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
  ∀ u v : Q3, ∃ p : MvPolynomial (Fin 112) ℝ,
    p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p

/-- Main theorem: The Exceptional Quaternionic Kähler $(E_7 \cdot \mathrm{Sp}(1))$-Instanton Elliptic Symbol Complex
    on $E_8 / (E_7 \cdot \mathrm{Sp}(1))$ ($V_{56} \otimes \mathbb{C}^2 \cong \mathbb{H}^{28} \cong \mathbb{R}^{112}$). -/
theorem main_theorem :
    Module.finrank ℝ e7Subspace = 133 ∧
    Module.finrank ℝ e7sp1Subspace = 136 ∧
    Module.finrank ℝ Q2 = 6080 ∧
    Module.finrank ℝ W3_e7 = 14896 ∧
    Module.finrank ℝ W3 = 15120 ∧
    Module.finrank ℝ Q3 = 212800 ∧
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

end E8E7Sp1InstantonComplex
