import Mathlib
namespace E8So16InstantonComplex
noncomputable section
def pop8 (m : ℕ) : ℕ := ((List.range 8).filter fun k => (m >>> k) % 2 = 1).length
def canon64 : List ℕ := (List.range 128).filter fun m => pop8 m % 2 = 0
def maskOf (i : Fin 64) : ℕ := canon64.getD i.val 0
def bSgn (m : ℕ) : ℤ :=
  let s := (List.range 8).filter fun k => (m >>> k) % 2 = 1
  let sc := (List.range 8).filter fun k => (m >>> k) % 2 = 0
  let inv := (s.flatMap fun a => sc.filter fun b => b < a).length
  if (inv + (s.length / 2)) % 2 = 1 then -1 else 1
def jwSign (m k : ℕ) : ℤ :=
  let c := ((List.range k).filter fun j => (m >>> j) % 2 = 1).length
  if c % 2 = 1 then -1 else 1
def actFerm (isCre : Bool) (k m : ℕ) : Option (ℕ × ℤ) :=
  let bit := (m >>> k) % 2 = 1
  if isCre then
    if bit then none else some (m ||| (1 <<< k), jwSign m k)
  else
    if !bit then none else some (m ^^^ (1 <<< k), jwSign m k)
def quadElem (c1 : Bool) (k1 : ℕ) (c2 : Bool) (k2 : ℕ) (t s : ℕ) : ℤ :=
  match actFerm c2 k2 s with
  | none => 0
  | some (m1, s2) => match actFerm c1 k1 m1 with
    | none => 0
    | some (m2, s1) => if m2 = t then s1 * s2 else 0
def pairs28 : List (ℕ × ℕ) := (List.range 8).flatMap fun a => ((List.range 8).filter (fun b => a < b)).map fun b => (a, b)
def so16FockEntry (g : Fin 120) (t s : ℕ) : ℤ × ℤ :=
  if g.val < 8 then
    if t = s then (0, if (s >>> g.val) % 2 = 1 then 1 else -1) else (0, 0)
  else
    let idx := g.val - 8
    let (a, b) := pairs28.getD (idx / 4) (0, 1)
    let typ := idx % 4
    if typ = 0 then (quadElem true a false b t s - quadElem true b false a t s, 0)
    else if typ = 1 then (0, quadElem true a false b t s + quadElem true b false a t s)
    else if typ = 2 then (quadElem true a true b t s + quadElem false a false b t s, 0)
    else (0, quadElem true a true b t s - quadElem false a false b t s)
def so16Entry (g : Fin 120) (r c : Fin 128) : ℤ :=
  let r0 : Fin 64 := ⟨r.val % 64, Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 64 := ⟨c.val % 64, Nat.mod_lt _ (by decide)⟩
  let mr := maskOf r0
  let mc := maskOf c0
  let mcComp := mc ^^^ 255
  let epsC := bSgn mc
  let (re1, im1) := so16FockEntry g mr mc
  let (re2, im2) := so16FockEntry g mr mcComp
  if (r.val < 64) ∧ (c.val < 64) then re1 + epsC * re2
  else if (r.val < 64) ∧ !(c.val < 64) then -(im1 - epsC * im2)
  else if !(r.val < 64) ∧ (c.val < 64) then im1 + epsC * im2
  else re1 - epsC * re2
abbrev V := EuclideanSpace ℝ (Fin 128)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 128 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)
noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω := (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t => ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) * ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]
noncomputable def so16Form (g : Fin 120) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (so16Entry g (t.1 0) (t.1 1) : ℝ)
noncomputable def so16Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ (Set.range so16Form)
noncomputable def Q2 : Submodule ℝ (Form 2) := so16Subspaceᗮ
noncomputable def W3 : Submodule ℝ (Form 3) := Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ so16Subspace ∧ η = wedge1 ξ ω }
noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ
noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)
noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
def IsHomogeneousPolySymbol (deg : ℕ) (D : V → Q3 →ₗ[ℝ] Q3) : Prop := ∀ u v : Q3, ∃ p : MvPolynomial (Fin 128) ℝ, p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p

def W4 : Submodule ℝ (Form 4) := Submodule.span ℝ {η | ∃ (ξ : V) (ω : Form 3), ω ∈ W3 ∧ η = wedge1 ξ ω}
def Q4 : Submodule ℝ (Form 4) := W4ᗮ
def d3 (ξ : V) : Q3 →ₗ[ℝ] Q4 := (Q4.orthogonalProjectionOnto : Form 4 →ₗ[ℝ] Q4).comp ((wedge1 ξ).comp Q3.subtype)
def gram3 (ξ : V) := (LinearMap.adjoint (d3 ξ)).comp (d3 ξ)
def SymbolLinear : Prop := ∃ (A : V →ₗ[ℝ] (Form 1 →ₗ[ℝ] Q2)) (B : V →ₗ[ℝ] (Q2 →ₗ[ℝ] Q3)) (C : V →ₗ[ℝ] (Q3 →ₗ[ℝ] Q4)), (∀ x, A x = d1 x) ∧ (∀ x, B x = d2 x) ∧ (∀ x, C x = d3 x)
def ComplexInclusions : Prop := ∀ x : V, LinearMap.range (d0 x) ≤ LinearMap.ker (d1 x) ∧ LinearMap.range (d1 x) ≤ LinearMap.ker (d2 x) ∧ LinearMap.range (d2 x) ≤ LinearMap.ker (d3 x)
def ForwardExact : Prop := ∀ x : V, x ≠ 0 → LinearMap.ker (d0 x) = ⊥ ∧ LinearMap.ker (d1 x) = LinearMap.range (d0 x) ∧ LinearMap.ker (d2 x) = LinearMap.range (d1 x) ∧ LinearMap.ker (d3 x) = LinearMap.range (d2 x)
def RealBounds : Prop := ∀ x : V, x ≠ 0 → 1 ≤ Module.finrank ℝ (LinearMap.range (d0 x)) ∧ 127 ≤ Module.finrank ℝ (LinearMap.range (d1 x)) ∧ 7881 ≤ Module.finrank ℝ (LinearMap.range (d2 x)) ∧ 318263 ≤ Module.finrank ℝ (LinearMap.range (d3 x))
def RealDims : Prop := Module.finrank ℝ so16Subspace = 120 ∧ Module.finrank ℝ Q2 = 8008 ∧ Module.finrank ℝ W3 = 15232 ∧ Module.finrank ℝ Q3 = 326144
def GapStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω
def Doubled (D : V → Q3 →ₗ[ℝ] Q3) : Prop := ∀ x : V, x ≠ 0 → LinearMap.ker (d0 x) = ⊥ ∧ LinearMap.ker (d1 x) = LinearMap.range (d0 x) ∧ LinearMap.ker (d2 x) = LinearMap.range (d1 x) ∧ LinearMap.ker (D x) = LinearMap.range (d2 x) ∧ LinearMap.ker (LinearMap.adjoint (d2 x)) = LinearMap.range (D x) ∧ LinearMap.ker (LinearMap.adjoint (d1 x)) = LinearMap.range (LinearMap.adjoint (d2 x)) ∧ LinearMap.ker (LinearMap.adjoint (d0 x)) = LinearMap.range (LinearMap.adjoint (d1 x)) ∧ LinearMap.range (LinearMap.adjoint (d0 x)) = ⊤
end
end E8So16InstantonComplex
