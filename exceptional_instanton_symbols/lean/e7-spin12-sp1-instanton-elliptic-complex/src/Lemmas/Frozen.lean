import Mathlib
namespace E7Spin12Sp1InstantonComplex
noncomputable section
def pop6 (m : ℕ) : ℕ := (m &&& 1) + ((m >>> 1) &&& 1) + ((m >>> 2) &&& 1) + ((m >>> 3) &&& 1) + ((m >>> 4) &&& 1) + ((m >>> 5) &&& 1)
def evenMasks32 : List ℕ := (List.range 64).filter fun m => pop6 m % 2 = 0
def maskOf (i : Fin 32) : ℕ := evenMasks32.getD i.val 0
def pairs66 : List (ℕ × ℕ) := (List.range 12).flatMap fun a => ((List.range 12).filter (fun b => a < b)).map fun b => (a, b)
def gammaApply (a m : ℕ) : ℕ × ℤ × ℤ :=
  let k := a / 2
  let prefixMask := (1 <<< k) - 1
  let sgn : ℤ := if pop6 (m &&& prefixMask) % 2 = 1 then -1 else 1
  let nm := m ^^^ (1 <<< k)
  if a % 2 = 0 then (nm, sgn, 0) else
    let im : ℤ := if ((m >>> k) &&& 1) = 0 then sgn else -sgn
    (nm, 0, im)
def spin12Lift32 (g : Fin 66) (r0 c0 : Fin 32) : ℤ × ℤ :=
  let (a, b) := pairs66.getD g.val (0, 1)
  let mIn := maskOf c0
  let mOut := maskOf r0
  let (m1, r1, i1) := gammaApply b mIn
  let (m2, r2, i2) := gammaApply a m1
  if m2 = mOut then (r2 * r1 - i2 * i1, r2 * i1 + i2 * r1) else (0, 0)
def spin12Entry (g : Fin 66) (r c : Fin 64) : ℤ :=
  let r0 : Fin 32 := ⟨r.val % 32, Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 32 := ⟨c.val % 32, Nat.mod_lt _ (by decide)⟩
  let (lr, li) := spin12Lift32 g r0 c0
  if (r.val < 32) ∧ (c.val < 32) then lr else if (r.val < 32) ∧ !(c.val < 32) then -li else if !(r.val < 32) ∧ (c.val < 32) then li else lr
def chargeJ32 (r0 c0 : Fin 32) : ℤ :=
  let mIn := maskOf c0
  let mOut := maskOf r0
  if mOut = 63 ^^^ mIn then if ((mIn &&& 1) + ((mIn >>> 2) &&& 1) + ((mIn >>> 4) &&& 1)) % 2 = 1 then -1 else 1 else 0
def sp1Entry (q : Fin 3) (r c : Fin 64) : ℤ :=
  let r0 : Fin 32 := ⟨r.val % 32, Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 32 := ⟨c.val % 32, Nat.mod_lt _ (by decide)⟩
  match q with
  | ⟨0, _⟩ => if r0 = c0 then if !(r.val < 32) ∧ (c.val < 32) then 1 else if (r.val < 32) ∧ !(c.val < 32) then -1 else 0 else 0
  | ⟨1, _⟩ => let v := chargeJ32 r0 c0; if (r.val < 32) ∧ (c.val < 32) then v else if !(r.val < 32) ∧ !(c.val < 32) then -v else 0
  | ⟨2, _⟩ => let v := chargeJ32 r0 c0; if !(r.val < 32) ∧ (c.val < 32) then v else if (r.val < 32) ∧ !(c.val < 32) then v else 0
abbrev V := EuclideanSpace ℝ (Fin 64)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 64 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)
noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω := (EuclideanSpace.equiv (IncTuple (k+1)) ℝ).symm fun t => ∑ j : Fin (k+1), ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) * ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]
noncomputable def spin12Form (g : Fin 66) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (spin12Entry g (t.1 0) (t.1 1) : ℝ)
noncomputable def sp1Form (q : Fin 3) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (sp1Entry q (t.1 0) (t.1 1) : ℝ)
noncomputable def spin12Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ (Set.range spin12Form)
noncomputable def spin12sp1Subspace : Submodule ℝ (Form 2) := spin12Subspace ⊔ Submodule.span ℝ (Set.range sp1Form)
noncomputable def Q2 : Submodule ℝ (Form 2) := spin12sp1Subspaceᗮ
noncomputable def W3_spin12 : Submodule ℝ (Form 3) := Submodule.span ℝ {η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ spin12Subspace ∧ η = wedge1 ξ ω}
noncomputable def W3 : Submodule ℝ (Form 3) := Submodule.span ℝ {η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ spin12sp1Subspace ∧ η = wedge1 ξ ω}
noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ
noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)
noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
def IsHomogeneousPolySymbol (deg : ℕ) (D : V → Q3 →ₗ[ℝ] Q3) : Prop := ∀ u v : Q3, ∃ p : MvPolynomial (Fin 64) ℝ, p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p
def W4 : Submodule ℝ (Form 4) := Submodule.span ℝ {η | ∃ (x : V) (a : Form 3), a ∈ W3 ∧ η = wedge1 x a}
def Q4 : Submodule ℝ (Form 4) := W4ᗮ
def d3 (ξ : V) : Q3 →ₗ[ℝ] Q4 := (Q4.orthogonalProjectionOnto : Form 4 →ₗ[ℝ] Q4).comp ((wedge1 ξ).comp Q3.subtype)
def Gram3 (x : V) := (LinearMap.adjoint (d3 x)).comp (d3 x)
def Forward : Prop := ∀ x : V, x ≠ 0 → (d0 x).ker = ⊥ ∧ (d1 x).ker = (d0 x).range ∧ (d2 x).ker = (d1 x).range ∧ (d3 x).ker = (d2 x).range
def Gap : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖^2 * ‖ω‖^2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω
theorem wedge_linear {k : ℕ} : ∃ T : V →ₗ[ℝ] (Form k →ₗ[ℝ] Form (k+1)), ∀ x, T x = wedge1 x := by
  refine ⟨{toFun := fun x => wedge1 x, map_add' := ?_, map_smul' := ?_}, fun _ => rfl⟩
  · intro x y; ext a t; simp [wedge1, add_mul, mul_add, Finset.sum_add_distrib]
  · intro r x; ext a t; simp [wedge1, Finset.mul_sum, mul_assoc, mul_left_comm]
end
end E7Spin12Sp1InstantonComplex
