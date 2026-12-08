import Mathlib
namespace E6Sp4InstantonComplex
noncomputable section
def wedge4Sign (s1 s2 : List ℕ) : ℤ := let inv := (s1.flatMap fun a => s2.filter fun b => b < a).length; if inv % 2 = 1 then -1 else 1
def compList (s : List ℕ) : List ℕ := (List.range 8).filter fun x => !(s.contains x)
def blkPairs6 : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def basisTerms (k : Fin 42) : List (List ℕ × ℤ × ℤ) :=
  if k.val < 16 then
    let p := k.val / 2
    let isIm := (k.val % 2 = 1)
    let b1 := 2 + (p / 4)
    let b2 := 4 + ((p / 2) % 2)
    let b3 := 6 + (p % 2)
    let s := [0, b1, b2, b3]
    let sc := compList s
    let sg := wedge4Sign s sc
    if isIm then [(s, 0, 1), (sc, 0, -sg)] else [(s, 1, 0), (sc, sg, 0)]
  else if k.val < 40 then
    let idx := k.val - 16
    let p := idx / 2
    let isIm := (idx % 2 = 1)
    let bp := p / 2
    let (c1, c2) := blkPairs6.getD bp (0, 1)
    let rem := ([0, 1, 2, 3]).filter fun x => x != c1 && x != c2
    let p1 := rem.getD 0 2
    let p2 := rem.getD 1 3
    let x1 := 2 * c1
    let x2 := 2 * c2 + (p % 2)
    let mkSort (a b c d : ℕ) : List ℕ := (List.range 8).filter fun y => y = a || y = b || y = c || y = d
    let sA := mkSort x1 x2 (2 * p1) (2 * p1 + 1)
    let sB := mkSort x1 x2 (2 * p2) (2 * p2 + 1)
    let sAc := compList sA
    let sBc := compList sB
    let sgA := wedge4Sign sA sAc
    let sgB := wedge4Sign sB sBc
    if isIm then [(sA, 0, 1), (sB, 0, -1), (sAc, 0, -sgA), (sBc, 0, sgB)]
    else [(sA, 1, 0), (sB, -1, 0), (sAc, sgA, 0), (sBc, -sgB, 0)]
  else if k.val = 40 then [([0,1,2,3], 1, 0), ([4,5,6,7], 1, 0), ([0,1,4,5], -1, 0), ([2,3,6,7], -1, 0)]
  else [([0,1,2,3], 1, 0), ([4,5,6,7], 1, 0), ([0,1,4,5], 1, 0), ([2,3,6,7], 1, 0), ([0,1,6,7], -2, 0), ([2,3,4,5], -2, 0)]
def basisDenom (k : Fin 42) : ℝ := if k.val < 16 then Real.sqrt 2 else if k.val ≤ 40 then 2 else Real.sqrt 12
def sp4Gen8 (g : Fin 36) (a b : ℕ) : ℤ × ℤ :=
  if g.val < 4 then
    let k := g.val
    if a = 2*k ∧ b = 2*k then (0,1) else if a = 2*k+1 ∧ b = 2*k+1 then (0,-1) else (0,0)
  else if g.val < 8 then
    let k := g.val - 4
    if a = 2*k ∧ b = 2*k+1 then (1,0) else if a = 2*k+1 ∧ b = 2*k then (-1,0) else (0,0)
  else if g.val < 12 then
    let k := g.val - 8
    if a = 2*k ∧ b = 2*k+1 then (0,1) else if a = 2*k+1 ∧ b = 2*k then (0,1) else (0,0)
  else
    let idx := g.val - 12
    let (p,q) := blkPairs6.getD (idx / 4) (0,1)
    let typ := idx % 4
    if typ = 0 then
      if (a = 2*p ∧ b = 2*q) ∨ (a = 2*p+1 ∧ b = 2*q+1) then (1,0) else if (a = 2*q ∧ b = 2*p) ∨ (a = 2*q+1 ∧ b = 2*p+1) then (-1,0) else (0,0)
    else if typ = 1 then
      if (a = 2*p ∧ b = 2*q) ∨ (a = 2*q ∧ b = 2*p) then (0,1) else if (a = 2*p+1 ∧ b = 2*q+1) ∨ (a = 2*q+1 ∧ b = 2*p+1) then (0,-1) else (0,0)
    else if typ = 2 then
      if (a = 2*p ∧ b = 2*q+1) ∨ (a = 2*q ∧ b = 2*p+1) then (1,0) else if (a = 2*q+1 ∧ b = 2*p) ∨ (a = 2*p+1 ∧ b = 2*q) then (-1,0) else (0,0)
    else if (a = 2*p ∧ b = 2*q+1) ∨ (a = 2*q+1 ∧ b = 2*p) ∨ (a = 2*p+1 ∧ b = 2*q) ∨ (a = 2*q ∧ b = 2*p+1) then (0,1) else (0,0)
def replaceElem (a b : ℕ) (s : List ℕ) : Option (List ℕ × ℤ) :=
  if !(s.contains b) then none else if a = b then some (s,1) else if s.contains a then none else
    let pb := (s.filter (fun x => x < b)).length
    let rest := s.filter (fun x => x != b)
    let pa := (rest.filter (fun x => x < a)).length
    let s' := (rest.filter (fun x => x < a)) ++ [a] ++ (rest.filter (fun x => a < x))
    let sgn : ℤ := if (pb + pa) % 2 = 1 then -1 else 1
    some (s',sgn)
def sp4RawInt (g : Fin 36) (r c : Fin 42) : ℤ :=
  (basisTerms r).foldl (fun acc1 (sr, rr, ir) =>
    (basisTerms c).foldl (fun acc2 (sc, rc, ic) =>
      (List.range 8).foldl (fun acc3 b =>
        (List.range 8).foldl (fun acc4 a =>
          let (ga, gb) := sp4Gen8 g a b
          if ga = 0 ∧ gb = 0 then acc4
          else match replaceElem a b sc with
            | some (s', sg) =>
              if s' = sr then
                let pRe := ga * rc - gb * ic
                let pIm := ga * ic + gb * rc
                acc4 + sg * (rr * pRe + ir * pIm)
              else acc4
            | none => acc4
        ) acc3
      ) acc2
    ) acc1
  ) 0
def sp4Entry (g : Fin 36) (r c : Fin 42) : ℝ := (sp4RawInt g r c : ℝ) / (basisDenom r * basisDenom c)
abbrev V := EuclideanSpace ℝ (Fin 42)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 42 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)
def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k+1) where
  toFun ω := (EuclideanSpace.equiv (IncTuple (k+1)) ℝ).symm fun t => ∑ j : Fin (k+1), ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) * ω ⟨t.1 ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib,mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum,mul_left_comm]
def sp4Form (g : Fin 36) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => sp4Entry g (t.1 0) (t.1 1)
def sp4Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ (Set.range sp4Form)
def Q2 : Submodule ℝ (Form 2) := sp4Subspaceᗮ
def W3 : Submodule ℝ (Form 3) := Submodule.span ℝ {η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ sp4Subspace ∧ η = wedge1 ξ ω}
def Q3 : Submodule ℝ (Form 3) := W3ᗮ
def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)
def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
def IsHomogeneousPolySymbol (deg : ℕ) (D : V → Q3 →ₗ[ℝ] Q3) : Prop := ∀ u v : Q3, ∃ p : MvPolynomial (Fin 42) ℝ, p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p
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
end E6Sp4InstantonComplex
