import Mathlib

namespace F4Sp3Sp1InstantonComplex

noncomputable section

/-!
# The Exceptional Quaternionic Kähler $(F_4 / (\mathrm{Sp}(3) \cdot \mathrm{Sp}(1)))$-Instanton Elliptic Symbol Complex on $\Lambda^3_0(\mathbb{C}^6) \cong \mathbb{H}^7 \cong \mathbb{R}^{28}$

Companion to the real symmetric space $E_6/F_4$ ($\mathbb{R}^{26}$) and the Hermitian symmetric spaces
$E_6/(\mathrm{Spin}(10)\cdot\mathrm{U}(1))$ ($\mathbb{C}^{16} \cong \mathbb{R}^{32}$) and
$E_7/(E_6\cdot\mathrm{U}(1))$ ($\mathbb{C}^{27} \cong \mathbb{R}^{54}$):
consider the compact exceptional quaternionic Kähler (Wolf) symmetric space $F_4 / (\mathrm{Sp}(3) \cdot \mathrm{Sp}(1))$
with real isotropy representation $V = \Lambda^3_0(\mathbb{C}^6) \cong \mathbb{H}^7 \cong \mathbb{R}^{28}$.

On $\mathbb{C}^6$ with standard symplectic form $\omega = e_0 \wedge e_1 + e_2 \wedge e_3 + e_4 \wedge e_5$,
the 14-dimensional primitive subspace $\Lambda^3_0(\mathbb{C}^6) = \ker(c_\omega : \Lambda^3 \mathbb{C}^6 \to \mathbb{C}^6)$
admits an explicit orthonormal basis $B_{14}$ consisting of the 8 pure triples $e_a \wedge e_{2+b} \wedge e_{4+c}$
and the 6 normalized differences $\frac{1}{\sqrt{2}} e_k \wedge (\omega_{p_1} - \omega_{p_2})$,
yielding 21 mutually orthogonal generators of $\mathfrak{sp}(3)$ and 3 quaternionic generators $I_q, J_q, K_q$ of $\mathfrak{sp}(1)$
with real matrix entries solely in $\{0, \pm 1, \pm \sqrt{2}\}$.

Unlike Hermitian symmetric spaces (where $\mathfrak{u}(1)$ is absorbed in degree 3), here $\mathfrak{sp}(1)$ exhibits
strict quaternionic non-absorption: $\dim W_3(\mathfrak{sp}(3)) = 588 < 644 = \dim W_3(\mathfrak{sp}(3) \oplus \mathfrak{sp}(1))$,
producing the quotient dimensions:
$$0 \longrightarrow \mathbf{1} \xrightarrow{d_0(\xi)} \mathbf{28} \xrightarrow{d_1(\xi)}
  \mathbf{354} \xrightarrow{d_2(\xi)} \mathbf{2632},$$
with total palindromic real bundle rank $6{,}030 \ll 8{,}192 = 2^{13}$ (the half-spinor threshold on $\mathbb{R}^{28}$).
-/

/-- The 20 ordered triples `0 ≤ i < j < k < 6` indexing a basis of $\Lambda^3(\mathbb{C}^6)$. -/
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

/-- Entry `(t, col)` of the explicit `20 × 14` real orthonormal basis $B_{14}$ of primitive 3-forms $\Lambda^3_0(\mathbb{C}^6)$. -/
def primBasis (t : Fin 20) (col : Fin 14) : ℝ :=
  let tr := tripleOf t
  let c := col.val
  if c < 8 then
    let a := c / 4
    let b := 2 + ((c / 2) % 2)
    let d := 4 + (c % 2)
    if tr = (a, b, d) then 1 else 0
  else
    let k := c - 8
    let (p1a, p1b, p2a, p2b) :=
      if k < 2 then (2, 3, 4, 5)
      else if k < 4 then (0, 1, 4, 5)
      else (0, 1, 2, 3)
    let s : ℤ := wedgeSign3 k p1a p1b tr - wedgeSign3 k p2a p2b tr
    (s : ℝ) / Real.sqrt 2

/-- The 21 explicit real/imaginary matrix generators of $\mathfrak{sp}(3)$ on $\mathbb{C}^6$,
    returned as `(Re X_{r,c}, Im X_{r,c}) ∈ ℤ × ℤ` for generator index `g : Fin 21`. -/
def sp3Gen6 (g : Fin 21) (r c : Fin 6) : ℤ × ℤ :=
  let rv := r.val; let cv := c.val
  if g.val < 9 then
    let a := g.val / 3
    let mode := g.val % 3
    let u := 2 * a; let v := 2 * a + 1
    if mode = 0 then
      (0, (if rv = u ∧ cv = u then 1 else 0) - (if rv = v ∧ cv = v then 1 else 0))
    else if mode = 1 then
      ((if rv = u ∧ cv = v then 1 else 0) - (if rv = v ∧ cv = u then 1 else 0), 0)
    else
      (0, (if rv = u ∧ cv = v then 1 else 0) + (if rv = v ∧ cv = u then 1 else 0))
  else
    let idx := g.val - 9
    let pairIdx := idx / 4
    let mode := idx % 4
    let (a, b) := if pairIdx = 0 then (0, 1) else if pairIdx = 1 then (0, 2) else (1, 2)
    let u0 := 2 * a; let u1 := 2 * a + 1; let v0 := 2 * b; let v1 := 2 * b + 1
    if mode = 0 then
      ((if rv = u0 ∧ cv = v0 then 1 else 0) - (if rv = v0 ∧ cv = u0 then 1 else 0)
       + (if rv = u1 ∧ cv = v1 then 1 else 0) - (if rv = v1 ∧ cv = u1 then 1 else 0), 0)
    else if mode = 1 then
      (0, (if rv = u0 ∧ cv = v0 then 1 else 0) + (if rv = v0 ∧ cv = u0 then 1 else 0)
          - (if rv = u1 ∧ cv = v1 then 1 else 0) - (if rv = v1 ∧ cv = u1 then 1 else 0))
    else if mode = 2 then
      ((if rv = u0 ∧ cv = v1 then 1 else 0) - (if rv = v1 ∧ cv = u0 then 1 else 0)
       - (if rv = u1 ∧ cv = v0 then 1 else 0) + (if rv = v0 ∧ cv = u1 then 1 else 0), 0)
    else
      (0, (if rv = u0 ∧ cv = v1 then 1 else 0) + (if rv = v1 ∧ cv = u0 then 1 else 0)
          + (if rv = u1 ∧ cv = v0 then 1 else 0) + (if rv = v0 ∧ cv = u1 then 1 else 0))

/-- Induced derivation action of `sp3Gen6 g` on $\Lambda^3(\mathbb{C}^6)$ at entry `(tOut, tIn)` as `(Re, Im) ∈ ℤ × ℤ`. -/
def sp3Lift20 (g : Fin 21) (tOut tIn : Fin 20) : ℤ × ℤ :=
  let (i, j, k) := tripleOf tIn
  let trOut := tripleOf tOut
  let term (pos : Fin 3) : ℤ × ℤ :=
    let ic : Fin 6 :=
      match pos with
      | ⟨0, _⟩ => ⟨i % 6, Nat.mod_lt _ (by decide)⟩
      | ⟨1, _⟩ => ⟨j % 6, Nat.mod_lt _ (by decide)⟩
      | ⟨2, _⟩ => ⟨k % 6, Nat.mod_lt _ (by decide)⟩
    ∑ m : Fin 6,
      let (vr, vi) := sp3Gen6 g m ic
      let s : ℤ :=
        match pos with
        | ⟨0, _⟩ => wedgeSign3 m.val j k trOut
        | ⟨1, _⟩ => wedgeSign3 i m.val k trOut
        | ⟨2, _⟩ => wedgeSign3 i j m.val trOut
      (s * vr, s * vi)
  let t0 := term 0; let t1 := term 1; let t2 := term 2
  (t0.1 + t1.1 + t2.1, t0.2 + t1.2 + t2.2)

/-- Realified matrix entry `(r, c) ∈ Fin 28 × Fin 28` of the `g`-th generator of $\mathfrak{sp}(3)$ on $\mathbb{R}^{28}$
    (real part `0..13`, imaginary part `14..27`). -/
def sp3Entry (g : Fin 21) (r c : Fin 28) : ℝ :=
  let r0 : Fin 14 := ⟨r.val % 14, Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 14 := ⟨c.val % 14, Nat.mod_lt _ (by decide)⟩
  let lr : ℝ := ∑ tOut : Fin 20, ∑ tIn : Fin 20,
    primBasis tOut r0 * ((sp3Lift20 g tOut tIn).1 : ℝ) * primBasis tIn c0
  let li : ℝ := ∑ tOut : Fin 20, ∑ tIn : Fin 20,
    primBasis tOut r0 * ((sp3Lift20 g tOut tIn).2 : ℝ) * primBasis tIn c0
  if (r.val < 14) ∧ (c.val < 14) then lr
  else if (r.val < 14) ∧ !(c.val < 14) then -li
  else if !(r.val < 14) ∧ (c.val < 14) then li
  else lr

/-- Symplectic flip `J_6` on $\mathbb{C}^6$: `J_6(e_{2a}) = e_{2a+1}`, `J_6(e_{2a+1}) = -e_{2a}`. -/
def j6Map (u : ℕ) : ℕ × ℤ :=
  if u % 2 = 0 then (u + 1, 1) else (u - 1, -1)

/-- Induced real matrix entry `(tOut, tIn)` of the quaternionic structure $j$ on $\Lambda^3(\mathbb{C}^6)$. -/
def quatJ20 (tOut tIn : Fin 20) : ℤ :=
  let (i, j, k) := tripleOf tIn
  let (i', si) := j6Map i
  let (j', sj) := j6Map j
  let (k', sk) := j6Map k
  si * sj * sk * wedgeSign3 i' j' k' (tripleOf tOut)

/-- Matrix entry `(r0, c0) ∈ Fin 14 × Fin 14` of $j$ restricted to the primitive basis $B_{14}$. -/
def quatJ14 (r0 c0 : Fin 14) : ℝ :=
  ∑ tOut : Fin 20, ∑ tIn : Fin 20,
    primBasis tOut r0 * (quatJ20 tOut tIn : ℝ) * primBasis tIn c0

/-- Realified matrix entries of the 3 quaternionic generators $I_q, J_q, K_q = I_q J_q$ of $\mathfrak{sp}(1)$ on $\mathbb{R}^{28}$. -/
def sp1Entry (q : Fin 3) (r c : Fin 28) : ℝ :=
  let r0 : Fin 14 := ⟨r.val % 14, Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 14 := ⟨c.val % 14, Nat.mod_lt _ (by decide)⟩
  match q with
  | ⟨0, _⟩ =>
    if r0 = c0 then
      if !(r.val < 14) ∧ (c.val < 14) then 1
      else if (r.val < 14) ∧ !(c.val < 14) then -1
      else 0
    else 0
  | ⟨1, _⟩ =>
    let v := quatJ14 r0 c0
    if (r.val < 14) ∧ (c.val < 14) then v
    else if !(r.val < 14) ∧ !(c.val < 14) then -v
    else 0
  | ⟨2, _⟩ =>
    let v := quatJ14 r0 c0
    if !(r.val < 14) ∧ (c.val < 14) then v
    else if (r.val < 14) ∧ !(c.val < 14) then v
    else 0

abbrev V := EuclideanSpace ℝ (Fin 28)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 28 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)

noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω :=
    (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t =>
      ∑ j : Fin (k + 1),
        ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) *
          ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]

noncomputable def sp3Form (g : Fin 21) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => sp3Entry g (t.1 0) (t.1 1)

noncomputable def sp1Form (q : Fin 3) : Form 2 :=
  (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => sp1Entry q (t.1 0) (t.1 1)

/-- The 21-dimensional Lie algebra $\mathfrak{sp}(3) \subset \mathfrak{so}(28)$. -/
noncomputable def sp3Subspace : Submodule ℝ (Form 2) :=
  Submodule.span ℝ (Set.range sp3Form)

/-- The 24-dimensional full isotropy algebra $\mathfrak{sp}(3) \oplus \mathfrak{sp}(1) \subset \mathfrak{so}(28)$
    of the exceptional Wolf space $F_4 / (\mathrm{Sp}(3) \cdot \mathrm{Sp}(1))$. -/
noncomputable def sp3sp1Subspace : Submodule ℝ (Form 2) :=
  sp3Subspace ⊔ Submodule.span ℝ (Set.range sp1Form)

noncomputable def Q2 : Submodule ℝ (Form 2) := sp3sp1Subspaceᗮ

noncomputable def W3_sp3 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ sp3Subspace ∧ η = wedge1 ξ ω }

noncomputable def W3 : Submodule ℝ (Form 3) :=
  Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ sp3sp1Subspace ∧ η = wedge1 ξ ω }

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
  ∀ u v : Q3, ∃ p : MvPolynomial (Fin 28) ℝ,
    p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p

/-- Main theorem: The Exceptional Quaternionic Kähler $(\mathrm{Sp}(3) \cdot \mathrm{Sp}(1))$-Instanton
    Elliptic Symbol Complex on $F_4 / (\mathrm{Sp}(3) \cdot \mathrm{Sp}(1))$ ($\Lambda^3_0(\mathbb{C}^6) \cong \mathbb{R}^{28}$). -/
theorem main_theorem :
    Module.finrank ℝ sp3Subspace = 21 ∧
    Module.finrank ℝ sp3sp1Subspace = 24 ∧
    Module.finrank ℝ Q2 = 354 ∧
    Module.finrank ℝ W3_sp3 = 588 ∧
    Module.finrank ℝ W3 = 644 ∧
    Module.finrank ℝ Q3 = 2632 ∧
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

end F4Sp3Sp1InstantonComplex
