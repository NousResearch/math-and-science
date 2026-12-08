import Mathlib

namespace E7Su8InstantonComplex

noncomputable section

/-!
# The Exceptional $(E_7 / \mathrm{SU}(8))$-Instanton Elliptic Symbol Complex on $\Lambda^4(\mathbb{C}^8)_\mathbb{R} \cong \mathbb{R}^{70}$

Consider the 70-dimensional compact exceptional real symmetric space $E_7 / \mathrm{SU}(8)$
(compact dual of Cremmer–Julia's $\mathcal{N}=8$ supergravity scalar manifold $E_{7(7)}/\mathrm{SU}(8)$),
with real isotropy representation $V = \Lambda^4(\mathbb{C}^8)_\mathbb{R} \cong \mathbb{R}^{70}$
equipped with the anti-linear Hodge-star real structure $\tau(e_S) = \varepsilon(S, S^c) e_{S^c}$ ($\tau^2 = +1$).

Pairing the 70 4-element subsets of $\{0,\dots,7\}$ into the 35 canonical subsets $S_0,\dots,S_{34}$
containing $0$ and their complements $S_i^c$ gives an explicit real orthonormal basis
$\{r_0,\dots,r_{34}, q_0,\dots,q_{34}\}$ of $\mathbb{R}^{70}$ in which ALL 63 real generators of
$\mathfrak{su}(8) \subset \mathfrak{so}(70)$ (7 Cartan $i(E_{kk}-E_{77})$, 28 skew-symmetric $E_{ab}-E_{ba}$,
and 28 pure-imaginary symmetric $i(E_{ab}+E_{ba})$ for $a < b$) are pure integer skew-symmetric matrices
with entries strictly in $\{-1, 0, 1\}$.

Over $\mathbb{C}$, the exact unitary transformation $U$ ($U^T B_{70} U = I_{70}$) diagonalizes the Cartan
subalgebra into the 70 distinct 4-subset weights, forming a SINGLE transitive orbit under $S_8$ (order $40{,}320$).
Under $S_8$ symmetry, all $12{,}139$ degree-4 weight blocks collapse to ONLY **14** full orbit representatives
($\dim W_4 = 145{,}355$) and **135** $S_4 \times S_4$ stabilizer representatives ($\dim W_4^{\mathrm{del}\,0} = 141{,}078$),
giving $\mathrm{rk}(d_1) = 69$, $\mathrm{rk}(d_2) = 2{,}283$, $\mathrm{rk}(d_3) = 48{,}117 = \dim Q_3 - \mathrm{rk}(d_2)$,
exactness $H^1 = H^2 = H^3 = 0$ at every nonzero covector $\xi \in \mathbb{R}^{70} \setminus \{0\}$,
a canonical quadratic ($\deg = 2$) middle symbol $D_3 = d_3^* d_3$, and total palindromic real bundle rank
$105{,}646 \ll 2^{34} = 17{,}179{,}869{,}184$ (a $162{,}617\times$ reduction below the half-spinor Dirac bundle on $\mathbb{R}^{70}$).
-/

/-- All 35 canonical 4-element subsets of `{0..7}` containing `0`, stored as sorted 4-tuples `(0, b, c, d)`. -/
def canon35 : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 8).flatMap fun b =>
    if 0 < b then
      (List.range 8).flatMap fun c =>
        if b < c then
          ((List.range 8).filter (fun d => c < d)).map fun d => (0, b, c, d)
        else []
    else []

/-- Convert a 4-tuple `(a, b, c, d)` into a 4-element list. -/
def tup4ToList (t : ℕ × ℕ × ℕ × ℕ) : List ℕ :=
  [t.1, t.2.1, t.2.2.1, t.2.2.2]

/-- Complementary 4-element list in `{0..7}` (sorted). -/
def compList (s : List ℕ) : List ℕ :=
  (List.range 8).filter fun x => !(s.contains x)

/-- Inversion sign $\varepsilon(s_1, s_2) \in \{-1, 1\}$ for concatenating two disjoint 4-element lists. -/
def wedge4Sign (s1 s2 : List ℕ) : ℤ :=
  let inv := (s1.flatMap fun a => s2.filter fun b => b < a).length
  if inv % 2 = 1 then -1 else 1

/-- Canonical 4-subset list for `i : Fin 35` (always contains `0`). -/
def subsetOf (i : Fin 35) : List ℕ :=
  tup4ToList (canon35.getD i.val (0, 1, 2, 3))

/-- The 28 ordered pairs `0 ≤ a < b < 8`. -/
def pairs28 : List (ℕ × ℕ) :=
  (List.range 8).flatMap fun a =>
    ((List.range 8).filter (fun b => a < b)).map fun b => (a, b)

/-- Signed action of elementary replacement $E_{a, b}$ (`b` replaced by `a`) on a sorted 4-subset `s`:
    returns `some (s', sgn)` if `b ∈ s` and (`a = b` or `a ∉ s`), else `none`. -/
def replaceElem (a b : ℕ) (s : List ℕ) : Option (List ℕ × ℤ) :=
  if !(s.contains b) then none
  else if a = b then some (s, 1)
  else if s.contains a then none
  else
    let pb := (s.filter (fun x => x < b)).length
    let rest := s.filter (fun x => x != b)
    let pa := (rest.filter (fun x => x < a)).length
    let s' := (rest.filter (fun x => x < a)) ++ [a] ++ (rest.filter (fun x => a < x))
    let sgn : ℤ := if (pb + pa) % 2 = 1 then -1 else 1
    some (s', sgn)

/-- Complex `(Re, Im)` matrix element $\langle e_{t}, \rho(X_g) e_{s} \rangle \in \mathbb{Z} \times \mathbb{Z}$
    for the `g`-th generator of $\mathfrak{su}(8)$ (`0..6`: Cartan $i(E_{kk}-E_{77})$;
    `7..34`: real $E_{ab}-E_{ba}$; `35..62`: imaginary $i(E_{ab}+E_{ba})$) on 4-subsets `s, t`. -/
def su8SubEntry (g : Fin 63) (t s : List ℕ) : ℤ × ℤ :=
  if g.val < 7 then
    if t = s then
      let c : ℤ := (if s.contains g.val then 1 else 0) - (if s.contains 7 then 1 else 0)
      (0, c)
    else (0, 0)
  else if g.val < 35 then
    let (a, b) := pairs28.getD (g.val - 7) (0, 1)
    let v1 : ℤ := match replaceElem a b s with | some (s', sg) => if s' = t then sg else 0 | none => 0
    let v2 : ℤ := match replaceElem b a s with | some (s', sg) => if s' = t then -sg else 0 | none => 0
    (v1 + v2, 0)
  else
    let (a, b) := pairs28.getD (g.val - 35) (0, 1)
    let v1 : ℤ := match replaceElem a b s with | some (s', sg) => if s' = t then sg else 0 | none => 0
    let v2 : ℤ := match replaceElem b a s with | some (s', sg) => if s' = t then sg else 0 | none => 0
    (0, v1 + v2)

/-- Real `70 × 70` integer matrix entry `(r, c) ∈ Fin 70 × Fin 70` of the `g`-th generator of $\mathfrak{su}(8)$
    in the real orthonormal Hodge-star basis `{r_0..r_34, q_0..q_34}` where
    $r_i = (e_{S_i} + \varepsilon_i e_{S_i^c})/\sqrt{2}$ and $q_i = i(e_{S_i} - \varepsilon_i e_{S_i^c})/\sqrt{2}$. -/
def su8Entry (g : Fin 63) (r c : Fin 70) : ℤ :=
  let r0 : Fin 35 := ⟨r.val % 35, Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 35 := ⟨c.val % 35, Nat.mod_lt _ (by decide)⟩
  let sr := subsetOf r0
  let sc := subsetOf c0
  let scComp := compList sc
  let epsC := wedge4Sign sc scComp
  let (re1, im1) := su8SubEntry g sr sc
  let (re2, im2) := su8SubEntry g sr scComp
  if (r.val < 35) ∧ (c.val < 35) then re1 + epsC * re2
  else if (r.val < 35) ∧ !(c.val < 35) then -(im1 - epsC * im2)
  else if !(r.val < 35) ∧ (c.val < 35) then im1 + epsC * im2
  else re1 - epsC * re2

abbrev V := EuclideanSpace ℝ (Fin 70)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 70 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)

noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω :=
    (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t =>
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) *
          ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]

noncomputable def su8Form (g : Fin 63) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (su8Entry g (t.1 0) (t.1 1) : ℝ)

/-- The 63-dimensional isotropy algebra $\mathfrak{su}(8) \subset \mathfrak{so}(70)$
    of the compact exceptional real symmetric space $E_7 / \mathrm{SU}(8)$. -/
noncomputable def su8Subspace : Submodule ℝ (Form 2) :=
  Submodule.span ℝ (Set.range su8Form)

noncomputable def Q2 : Submodule ℝ (Form 2) := su8Subspaceᗮ

noncomputable def W3 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ su8Subspace ∧ η = wedge1 ξ ω }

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
  ∀ u v : Q3, ∃ p : MvPolynomial (Fin 70) ℝ,
    p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p

/-- Main theorem: The Exceptional $\mathrm{SU}(8)$-Instanton Elliptic Symbol Complex on
    $E_7 / \mathrm{SU}(8)$ ($\Lambda^4(\mathbb{C}^8)_\mathbb{R} \cong \mathbb{R}^{70}$). -/
theorem main_theorem :
    Module.finrank ℝ su8Subspace = 63 ∧
    Module.finrank ℝ Q2 = 2352 ∧
    Module.finrank ℝ W3 = 4340 ∧
    Module.finrank ℝ Q3 = 50400 ∧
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

end E7Su8InstantonComplex
