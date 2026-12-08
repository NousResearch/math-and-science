import Mathlib
namespace E7Su8InstantonComplex
noncomputable section
def canon35 : List (ℕ × ℕ × ℕ × ℕ) := (List.range 8).flatMap fun b => if 0 < b then (List.range 8).flatMap fun c => if b < c then ((List.range 8).filter (fun d => c < d)).map fun d => (0,b,c,d) else [] else []
def tup4ToList (t : ℕ × ℕ × ℕ × ℕ) : List ℕ := [t.1,t.2.1,t.2.2.1,t.2.2.2]
def compList (s : List ℕ) : List ℕ := (List.range 8).filter fun x => !(s.contains x)
def wedge4Sign (s1 s2 : List ℕ) : ℤ := let inv := (s1.flatMap fun a => s2.filter fun b => b < a).length; if inv % 2 = 1 then -1 else 1
def subsetOf (i : Fin 35) : List ℕ := tup4ToList (canon35.getD i.val (0,1,2,3))
def pairs28 : List (ℕ × ℕ) := (List.range 8).flatMap fun a => ((List.range 8).filter (fun b => a < b)).map fun b => (a,b)
def replaceElem (a b : ℕ) (s : List ℕ) : Option (List ℕ × ℤ) :=
  if !(s.contains b) then none else if a = b then some (s,1) else if s.contains a then none else
    let pb := (s.filter (fun x => x < b)).length
    let rest := s.filter (fun x => x != b)
    let pa := (rest.filter (fun x => x < a)).length
    let s' := (rest.filter (fun x => x < a)) ++ [a] ++ (rest.filter (fun x => a < x))
    let sgn : ℤ := if (pb + pa) % 2 = 1 then -1 else 1
    some (s',sgn)
def su8SubEntry (g : Fin 63) (t s : List ℕ) : ℤ × ℤ :=
  if g.val < 7 then if t = s then let c : ℤ := (if s.contains g.val then 1 else 0) - (if s.contains 7 then 1 else 0); (0,c) else (0,0)
  else if g.val < 35 then
    let (a,b) := pairs28.getD (g.val - 7) (0,1)
    let v1 : ℤ := match replaceElem a b s with | some (s',sg) => if s' = t then sg else 0 | none => 0
    let v2 : ℤ := match replaceElem b a s with | some (s',sg) => if s' = t then -sg else 0 | none => 0
    (v1+v2,0)
  else
    let (a,b) := pairs28.getD (g.val - 35) (0,1)
    let v1 : ℤ := match replaceElem a b s with | some (s',sg) => if s' = t then sg else 0 | none => 0
    let v2 : ℤ := match replaceElem b a s with | some (s',sg) => if s' = t then sg else 0 | none => 0
    (0,v1+v2)
def su8Entry (g : Fin 63) (r c : Fin 70) : ℤ :=
  let r0 : Fin 35 := ⟨r.val % 35,Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 35 := ⟨c.val % 35,Nat.mod_lt _ (by decide)⟩
  let sr := subsetOf r0; let sc := subsetOf c0; let scComp := compList sc; let epsC := wedge4Sign sc scComp
  let (re1,im1) := su8SubEntry g sr sc; let (re2,im2) := su8SubEntry g sr scComp
  if (r.val < 35) ∧ (c.val < 35) then re1 + epsC * re2 else if (r.val < 35) ∧ !(c.val < 35) then -(im1 - epsC * im2) else if !(r.val < 35) ∧ (c.val < 35) then im1 + epsC * im2 else re1 - epsC * re2
abbrev V := EuclideanSpace ℝ (Fin 70)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 70 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)
noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k+1) where
  toFun ω := (EuclideanSpace.equiv (IncTuple (k+1)) ℝ).symm fun t => ∑ j : Fin (k+1), ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) * ω ⟨t.1 ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib,mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum,mul_left_comm]
noncomputable def su8Form (g : Fin 63) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (su8Entry g (t.1 0) (t.1 1) : ℝ)
noncomputable def su8Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ (Set.range su8Form)
noncomputable def Q2 : Submodule ℝ (Form 2) := su8Subspaceᗮ
noncomputable def W3 : Submodule ℝ (Form 3) := Submodule.span ℝ {η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ su8Subspace ∧ η = wedge1 ξ ω}
noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ
noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)
noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
def IsHomogeneousPolySymbol (deg : ℕ) (D : V → Q3 →ₗ[ℝ] Q3) : Prop := ∀ u v : Q3, ∃ p : MvPolynomial (Fin 70) ℝ, p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p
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
end E7Su8InstantonComplex
