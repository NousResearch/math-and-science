import Mathlib

namespace E6Su6Sp1InstantonComplex

noncomputable section

/-!
# The Exceptional Quaternionic Kähler $(E_6 / (\mathrm{SU}(6) \cdot \mathrm{Sp}(1)))$-Instanton Elliptic Symbol Complex on $\Lambda^3(\mathbb{C}^6) \cong \mathbb{H}^{10} \cong \mathbb{R}^{40}$

Consider the compact exceptional quaternionic Kähler (Wolf) symmetric space $E_6 / (\mathrm{SU}(6) \cdot \mathrm{Sp}(1))$
with real isotropy representation $V = \Lambda^3(\mathbb{C}^6) \cong \mathbb{H}^{10} \cong \mathbb{R}^{40}$.

Every one of the 38 generators (35 of $\mathfrak{su}(6)$ + 3 quaternionic generators $I_q, J_q, K_q$ of $\mathfrak{sp}(1)$
induced by the Hodge star $j = \star \circ \mathrm{conj}$ on $\Lambda^3(\mathbb{C}^6)$) has pure integer entries in $\{-1, 0, 1\}$.

Like $F_4/(\mathrm{Sp}(3)\cdot\mathrm{Sp}(1))$ on $\mathbb{R}^{28}$ (and unlike the Hermitian spaces where $\mathfrak{u}(1)$ is absorbed),
$\mathfrak{sp}(1)$ exhibits strict quaternionic non-absorption in degree 3:
$\dim W_3(\mathfrak{su}(6)) = 1{,}400 < 1{,}480 = \dim W_3(\mathfrak{su}(6) \oplus \mathfrak{sp}(1))$ (a jump of $+80 = 2 \cdot 40$),
producing the quotient dimensions:
$$0 \longrightarrow \mathbf{1} \xrightarrow{d_0(\xi)} \mathbf{40} \xrightarrow{d_1(\xi)}
  \mathbf{742} \xrightarrow{d_2(\xi)} \mathbf{8{,}400},$$
with total palindromic real bundle rank $18{,}366 \ll 524{,}288 = 2^{19}$ (a $28.5\times$ reduction below the half-spinor bundle on $\mathbb{R}^{40}$).
-/

/-- The 20 ordered triples `0 ≤ i < j < k < 6` indexing the canonical orthonormal basis of $\Lambda^3(\mathbb{C}^6)$. -/
def triples20 : List (ℕ × ℕ × ℕ) :=
  [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
   (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]

/-- The `t`-th triple in `triples20`. -/
def tripleOf (t : Fin 20) : ℕ × ℕ × ℕ :=
  triples20.getD t.val (0, 1, 2)

/-- Signed parity of sorting `(a, b, c)` into an ordered triple `t = (i, j, k)`: `1` even, `-1` odd, `0` otherwise. -/
def wedgeSign3 (a b c : ℕ) (t : ℕ × ℕ × ℕ) : ℤ :=
  let (i, j, k) := t
  if (a, b, c) = (i, j, k) ∨ (a, b, c) = (j, k, i) ∨ (a, b, c) = (k, i, j) then 1
  else if (a, b, c) = (i, k, j) ∨ (a, b, c) = (j, i, k) ∨ (a, b, c) = (k, j, i) then -1
  else 0

/-- The 15 ordered pairs `0 ≤ a < b < 6` indexing the off-diagonal generators of $\mathfrak{su}(6)$. -/
def pairs15 : List (ℕ × ℕ) :=
  [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

/-- The 35 explicit real/imaginary matrix generators of $\mathfrak{su}(6)$ on $\mathbb{C}^6$:
    `0..4` diagonal $i(E_{a,a}-E_{a+1,a+1})$, `5..19` real $E_{a,b}-E_{b,a}$, `20..34` imaginary $i(E_{a,b}+E_{b,a})$. -/
def su6Gen6 (g : Fin 35) (r c : Fin 6) : ℤ × ℤ :=
  let rv := r.val; let cv := c.val
  if g.val < 5 then
    let a := g.val
    (0, (if rv = a ∧ cv = a then 1 else 0) - (if rv = a + 1 ∧ cv = a + 1 then 1 else 0))
  else if g.val < 20 then
    let (a, b) := pairs15.getD (g.val - 5) (0, 1)
    ((if rv = a ∧ cv = b then 1 else 0) - (if rv = b ∧ cv = a then 1 else 0), 0)
  else
    let (a, b) := pairs15.getD (g.val - 20) (0, 1)
    (0, (if rv = a ∧ cv = b then 1 else 0) + (if rv = b ∧ cv = a then 1 else 0))

/-- Induced derivation action of `su6Gen6 g` on $\Lambda^3(\mathbb{C}^6)$ as `(Re, Im) ∈ ℤ × ℤ`. -/
def su6Lift20 (g : Fin 35) (tOut tIn : Fin 20) : ℤ × ℤ :=
  let (i, j, k) := tripleOf tIn
  let trOut := tripleOf tOut
  let term (pos : Fin 3) : ℤ × ℤ :=
    let ic : Fin 6 :=
      match pos with
      | ⟨0, _⟩ => ⟨i % 6, Nat.mod_lt _ (by decide)⟩
      | ⟨1, _⟩ => ⟨j % 6, Nat.mod_lt _ (by decide)⟩
      | ⟨2, _⟩ => ⟨k % 6, Nat.mod_lt _ (by decide)⟩
    ∑ m : Fin 6,
      let (vr, vi) := su6Gen6 g m ic
      let s : ℤ :=
        match pos with
        | ⟨0, _⟩ => wedgeSign3 m.val j k trOut
        | ⟨1, _⟩ => wedgeSign3 i m.val k trOut
        | ⟨2, _⟩ => wedgeSign3 i j m.val trOut
      (s * vr, s * vi)
  let t0 := term 0; let t1 := term 1; let t2 := term 2
  (t0.1 + t1.1 + t2.1, t0.2 + t1.2 + t2.2)

/-- Realified integer matrix entry `(r, c) ∈ Fin 40 × Fin 40` of the `g`-th generator of $\mathfrak{su}(6)$ on $\mathbb{R}^{40}$
    (real part `0..19`, imaginary part `20..39`). -/
def su6Entry (g : Fin 35) (r c : Fin 40) : ℤ :=
  let r0 : Fin 20 := ⟨r.val % 20, Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 20 := ⟨c.val % 20, Nat.mod_lt _ (by decide)⟩
  let (lr, li) := su6Lift20 g r0 c0
  if (r.val < 20) ∧ (c.val < 20) then lr
  else if (r.val < 20) ∧ !(c.val < 20) then -li
  else if !(r.val < 20) ∧ (c.val < 20) then li
  else lr

/-- Sign of the 6-element permutation `[i, j, k, l, m, n]` where `tIn = (i, j, k)` and `tOut = (l, m, n)` are disjoint complements, else `0`. -/
def hodgeJ20 (tOut tIn : Fin 20) : ℤ :=
  let (i, j, k) := tripleOf tIn
  let (l, m, n) := tripleOf tOut
  let xs : List ℕ := [i, j, k, l, m, n]
  if xs.Nodup then
    let invs : ℕ :=
      ((if i > j then 1 else 0) + (if i > k then 1 else 0) + (if i > l then 1 else 0) + (if i > m then 1 else 0) + (if i > n then 1 else 0)) +
      ((if j > k then 1 else 0) + (if j > l then 1 else 0) + (if j > m then 1 else 0) + (if j > n then 1 else 0)) +
      ((if k > l then 1 else 0) + (if k > m then 1 else 0) + (if k > n then 1 else 0)) +
      ((if l > m then 1 else 0) + (if l > n then 1 else 0)) +
      (if m > n then 1 else 0)
    if invs % 2 = 0 then 1 else -1
  else 0

/-- Realified integer matrix entries of the 3 quaternionic generators $I_q, J_q, K_q = I_q J_q$ of $\mathfrak{sp}(1)$ on $\mathbb{R}^{40}$. -/
def sp1Entry (q : Fin 3) (r c : Fin 40) : ℤ :=
  let r0 : Fin 20 := ⟨r.val % 20, Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 20 := ⟨c.val % 20, Nat.mod_lt _ (by decide)⟩
  match q with
  | ⟨0, _⟩ =>
    if r0 = c0 then
      if !(r.val < 20) ∧ (c.val < 20) then 1
      else if (r.val < 20) ∧ !(c.val < 20) then -1
      else 0
    else 0
  | ⟨1, _⟩ =>
    let v := hodgeJ20 r0 c0
    if (r.val < 20) ∧ (c.val < 20) then v
    else if !(r.val < 20) ∧ !(c.val < 20) then -v
    else 0
  | ⟨2, _⟩ =>
    let v := hodgeJ20 r0 c0
    if !(r.val < 20) ∧ (c.val < 20) then v
    else if (r.val < 20) ∧ !(c.val < 20) then v
    else 0

abbrev V := EuclideanSpace ℝ (Fin 40)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 40 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)

noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω :=
    (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t =>
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) *
          ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]

noncomputable def su6Form (g : Fin 35) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (su6Entry g (t.1 0) (t.1 1) : ℝ)

noncomputable def sp1Form (q : Fin 3) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (sp1Entry q (t.1 0) (t.1 1) : ℝ)

/-- The 35-dimensional Lie algebra $\mathfrak{su}(6) \subset \mathfrak{so}(40)$. -/
noncomputable def su6Subspace : Submodule ℝ (Form 2) :=
  Submodule.span ℝ (Set.range su6Form)

/-- The 38-dimensional full isotropy algebra $\mathfrak{su}(6) \oplus \mathfrak{sp}(1) \subset \mathfrak{so}(40)$
    of the exceptional Wolf space $E_6 / (\mathrm{SU}(6) \cdot \mathrm{Sp}(1))$. -/
noncomputable def su6sp1Subspace : Submodule ℝ (Form 2) :=
  su6Subspace ⊔ Submodule.span ℝ (Set.range sp1Form)

noncomputable def Q2 : Submodule ℝ (Form 2) := su6sp1Subspaceᗮ

noncomputable def W3_su6 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ su6Subspace ∧ η = wedge1 ξ ω }

noncomputable def W3 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ su6sp1Subspace ∧ η = wedge1 ξ ω }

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
  ∀ u v : Q3, ∃ p : MvPolynomial (Fin 40) ℝ,
    p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p

/-- Main theorem: The Exceptional Quaternionic Kähler $(\mathrm{SU}(6) \cdot \mathrm{Sp}(1))$-Instanton
    Elliptic Symbol Complex on $E_6 / (\mathrm{SU}(6) \cdot \mathrm{Sp}(1))$ ($\Lambda^3(\mathbb{C}^6) \cong \mathbb{R}^{40}$). -/
theorem main_theorem :
    Module.finrank ℝ su6Subspace = 35 ∧
    Module.finrank ℝ su6sp1Subspace = 38 ∧
    Module.finrank ℝ Q2 = 742 ∧
    Module.finrank ℝ W3_su6 = 1400 ∧
    Module.finrank ℝ W3 = 1480 ∧
    Module.finrank ℝ Q3 = 8400 ∧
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

end E6Su6Sp1InstantonComplex
