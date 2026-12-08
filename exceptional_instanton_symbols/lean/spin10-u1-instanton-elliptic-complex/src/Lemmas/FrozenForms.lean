import Mathlib
namespace Spin10InstantonComplex
noncomputable section
def popcount5 (n : ℕ) : ℕ := (n % 2) + ((n / 2) % 2) + ((n / 4) % 2) + ((n / 8) % 2) + ((n / 16) % 2)
def evenBit5 (u : Fin 16) : ℕ :=
  let v := u.val
  let p := (v % 2 + (v / 2) % 2 + (v / 4) % 2 + (v / 8) % 2) % 2
  2 * v + p
def evenIdx16 (b : ℕ) : Fin 16 := ⟨(b / 2) % 16, Nat.mod_lt _ (by decide)⟩
def applyGamma (m : Fin 10) (b : ℕ) : ℕ × Bool × Int :=
  let k := m.val / 2
  let mask := (1 <<< k) - 1
  let sgn : Int := if popcount5 (b &&& mask) % 2 = 1 then -1 else 1
  let bNew := b ^^^ (1 <<< k)
  if m.val % 2 = 0 then (bNew, false, sgn)
  else
    let bitK := (b >>> k) &&& 1
    (bNew, true, if bitK = 1 then -sgn else sgn)
def mulPhase (im1 : Bool) (s1 : Int) (im2 : Bool) (s2 : Int) : Bool × Int :=
  if im1 && im2 then (false, -(s1 * s2)) else (xor im1 im2, s1 * s2)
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
  toFun ω := (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t => ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) * ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]
noncomputable def spin10Form (i j : Fin 10) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => spin10Entry i j (t.1 0) (t.1 1)
noncomputable def kahlerForm : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => kahlerEntry (t.1 0) (t.1 1)
noncomputable def spin10Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ { ω : Form 2 | ∃ (i j : Fin 10), i < j ∧ ω = spin10Form i j }
noncomputable def spin10u1Subspace : Submodule ℝ (Form 2) := spin10Subspace ⊔ Submodule.span ℝ {kahlerForm}
noncomputable def Q2 : Submodule ℝ (Form 2) := spin10u1Subspaceᗮ
noncomputable def W3_spin10 : Submodule ℝ (Form 3) := Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ spin10Subspace ∧ η = wedge1 ξ ω }
noncomputable def W3 : Submodule ℝ (Form 3) := Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ spin10u1Subspace ∧ η = wedge1 ξ ω }
noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ
noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)
noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
def IsHomogeneousPolySymbol (deg : ℕ) (D : V → Q3 →ₗ[ℝ] Q3) : Prop := ∀ u v : Q3, ∃ p : MvPolynomial (Fin 32) ℝ, p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p
noncomputable def W4 : Submodule ℝ (Form 4) := Submodule.span ℝ {η | ∃ (x : V) (w : Form 3), w ∈ W3 ∧ η = wedge1 x w}
noncomputable def Q4 : Submodule ℝ (Form 4) := W4ᗮ
noncomputable def fourth (x : V) : Q3 →ₗ[ℝ] Q4 := (Q4.orthogonalProjectionOnto : Form 4 →ₗ[ℝ] Q4).comp ((wedge1 x).comp Q3.subtype)
noncomputable def middle (x : V) : Q3 →ₗ[ℝ] Q3 := (LinearMap.adjoint (fourth x)).comp (fourth x)
def ChainAt (x : V) : Prop := LinearMap.range (d0 x) ≤ LinearMap.ker (d1 x) ∧ LinearMap.range (d1 x) ≤ LinearMap.ker (d2 x) ∧ LinearMap.range (d2 x) ≤ LinearMap.ker (fourth x)
def RankAt (x : V) : Prop := 1 ≤ Module.finrank ℝ (LinearMap.range (d0 x)) ∧ 31 ≤ Module.finrank ℝ (LinearMap.range (d1 x)) ∧ 419 ≤ Module.finrank ℝ (LinearMap.range (d2 x)) ∧ 3101 ≤ Module.finrank ℝ (LinearMap.range (fourth x))
def PrefixAt (x : V) : Prop := LinearMap.ker (d0 x) = ⊥ ∧ LinearMap.ker (d1 x) = LinearMap.range (d0 x) ∧ LinearMap.ker (d2 x) = LinearMap.range (d1 x) ∧ LinearMap.ker (fourth x) = LinearMap.range (d2 x)
theorem wedge_parameter {k : ℕ} (x y : V) (r : ℝ) : @wedge1 k (x+y) = wedge1 x + wedge1 y ∧ @wedge1 k (r • x) = r • wedge1 x := by
  constructor
  · ext w t
    simp [wedge1, mul_add, add_mul, Finset.sum_add_distrib]
  · ext w t
    simp [wedge1, Finset.mul_sum, mul_left_comm, mul_assoc]
end
end Spin10InstantonComplex
