import Mathlib
namespace F4Sp3Sp1InstantonComplex
noncomputable section
def triples20 : List (ℕ × ℕ × ℕ) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),(1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]
def tripleOf (t : Fin 20) : ℕ × ℕ × ℕ := triples20.getD t.val (0,1,2)
def wedgeSign3 (a b c : ℕ) (t : ℕ × ℕ × ℕ) : ℤ :=
  let (i,j,k) := t
  if (a,b,c) = (i,j,k) ∨ (a,b,c) = (j,k,i) ∨ (a,b,c) = (k,i,j) then 1
  else if (a,b,c) = (i,k,j) ∨ (a,b,c) = (j,i,k) ∨ (a,b,c) = (k,j,i) then -1 else 0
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
    let (p1a, p1b, p2a, p2b) := if k < 2 then (2, 3, 4, 5) else if k < 4 then (0, 1, 4, 5) else (0, 1, 2, 3)
    let s : ℤ := wedgeSign3 k p1a p1b tr - wedgeSign3 k p2a p2b tr
    (s : ℝ) / Real.sqrt 2
def sp3Gen6 (g : Fin 21) (r c : Fin 6) : ℤ × ℤ :=
  let rv := r.val; let cv := c.val
  if g.val < 9 then
    let a := g.val / 3
    let mode := g.val % 3
    let u := 2 * a; let v := 2 * a + 1
    if mode = 0 then (0, (if rv = u ∧ cv = u then 1 else 0) - (if rv = v ∧ cv = v then 1 else 0))
    else if mode = 1 then ((if rv = u ∧ cv = v then 1 else 0) - (if rv = v ∧ cv = u then 1 else 0), 0)
    else (0, (if rv = u ∧ cv = v then 1 else 0) + (if rv = v ∧ cv = u then 1 else 0))
  else
    let idx := g.val - 9
    let pairIdx := idx / 4
    let mode := idx % 4
    let (a,b) := if pairIdx = 0 then (0,1) else if pairIdx = 1 then (0,2) else (1,2)
    let u0 := 2*a; let u1 := 2*a+1; let v0 := 2*b; let v1 := 2*b+1
    if mode = 0 then ((if rv = u0 ∧ cv = v0 then 1 else 0) - (if rv = v0 ∧ cv = u0 then 1 else 0) + (if rv = u1 ∧ cv = v1 then 1 else 0) - (if rv = v1 ∧ cv = u1 then 1 else 0), 0)
    else if mode = 1 then (0, (if rv = u0 ∧ cv = v0 then 1 else 0) + (if rv = v0 ∧ cv = u0 then 1 else 0) - (if rv = u1 ∧ cv = v1 then 1 else 0) - (if rv = v1 ∧ cv = u1 then 1 else 0))
    else if mode = 2 then ((if rv = u0 ∧ cv = v1 then 1 else 0) - (if rv = v1 ∧ cv = u0 then 1 else 0) - (if rv = u1 ∧ cv = v0 then 1 else 0) + (if rv = v0 ∧ cv = u1 then 1 else 0), 0)
    else (0, (if rv = u0 ∧ cv = v1 then 1 else 0) + (if rv = v1 ∧ cv = u0 then 1 else 0) + (if rv = u1 ∧ cv = v0 then 1 else 0) + (if rv = v0 ∧ cv = u1 then 1 else 0))
def sp3Lift20 (g : Fin 21) (tOut tIn : Fin 20) : ℤ × ℤ :=
  let (i,j,k) := tripleOf tIn
  let trOut := tripleOf tOut
  let term (pos : Fin 3) : ℤ × ℤ :=
    let ic : Fin 6 := match pos with
      | ⟨0,_⟩ => ⟨i % 6, Nat.mod_lt _ (by decide)⟩
      | ⟨1,_⟩ => ⟨j % 6, Nat.mod_lt _ (by decide)⟩
      | ⟨2,_⟩ => ⟨k % 6, Nat.mod_lt _ (by decide)⟩
    ∑ m : Fin 6,
      let (vr,vi) := sp3Gen6 g m ic
      let s : ℤ := match pos with
        | ⟨0,_⟩ => wedgeSign3 m.val j k trOut
        | ⟨1,_⟩ => wedgeSign3 i m.val k trOut
        | ⟨2,_⟩ => wedgeSign3 i j m.val trOut
      (s*vr,s*vi)
  let t0 := term 0; let t1 := term 1; let t2 := term 2
  (t0.1+t1.1+t2.1,t0.2+t1.2+t2.2)
def sp3Entry (g : Fin 21) (r c : Fin 28) : ℝ :=
  let r0 : Fin 14 := ⟨r.val%14,Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 14 := ⟨c.val%14,Nat.mod_lt _ (by decide)⟩
  let lr : ℝ := ∑ tOut : Fin 20, ∑ tIn : Fin 20, primBasis tOut r0 * ((sp3Lift20 g tOut tIn).1 : ℝ) * primBasis tIn c0
  let li : ℝ := ∑ tOut : Fin 20, ∑ tIn : Fin 20, primBasis tOut r0 * ((sp3Lift20 g tOut tIn).2 : ℝ) * primBasis tIn c0
  if (r.val < 14) ∧ (c.val < 14) then lr else if (r.val < 14) ∧ !(c.val < 14) then -li else if !(r.val < 14) ∧ (c.val < 14) then li else lr
def j6Map (u : ℕ) : ℕ × ℤ := if u % 2 = 0 then (u+1,1) else (u-1,-1)
def quatJ20 (tOut tIn : Fin 20) : ℤ :=
  let (i,j,k) := tripleOf tIn
  let (i',si) := j6Map i
  let (j',sj) := j6Map j
  let (k',sk) := j6Map k
  si*sj*sk*wedgeSign3 i' j' k' (tripleOf tOut)
def quatJ14 (r0 c0 : Fin 14) : ℝ := ∑ tOut : Fin 20, ∑ tIn : Fin 20, primBasis tOut r0 * (quatJ20 tOut tIn : ℝ) * primBasis tIn c0
def sp1Entry (q : Fin 3) (r c : Fin 28) : ℝ :=
  let r0 : Fin 14 := ⟨r.val%14,Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 14 := ⟨c.val%14,Nat.mod_lt _ (by decide)⟩
  match q with
  | ⟨0,_⟩ => if r0 = c0 then if !(r.val < 14) ∧ (c.val < 14) then 1 else if (r.val < 14) ∧ !(c.val < 14) then -1 else 0 else 0
  | ⟨1,_⟩ => let v := quatJ14 r0 c0; if (r.val < 14) ∧ (c.val < 14) then v else if !(r.val < 14) ∧ !(c.val < 14) then -v else 0
  | ⟨2,_⟩ => let v := quatJ14 r0 c0; if !(r.val < 14) ∧ (c.val < 14) then v else if (r.val < 14) ∧ !(c.val < 14) then v else 0
abbrev V := EuclideanSpace ℝ (Fin 28)
abbrev IncTuple (k : ℕ) := { t : Fin k → Fin 28 // StrictMono t }
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)
noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k + 1) where
  toFun ω := (EuclideanSpace.equiv (IncTuple (k+1)) ℝ).symm fun t => ∑ j : Fin (k+1), ((-1 : ℝ)^(j : ℕ)) * ξ (t.1 j) * ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]
noncomputable def sp3Form (g : Fin 21) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => sp3Entry g (t.1 0) (t.1 1)
noncomputable def sp1Form (q : Fin 3) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => sp1Entry q (t.1 0) (t.1 1)
noncomputable def sp3Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ (Set.range sp3Form)
noncomputable def sp3sp1Subspace : Submodule ℝ (Form 2) := sp3Subspace ⊔ Submodule.span ℝ (Set.range sp1Form)
noncomputable def Q2 : Submodule ℝ (Form 2) := sp3sp1Subspaceᗮ
noncomputable def W3_sp3 : Submodule ℝ (Form 3) := Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ sp3Subspace ∧ η = wedge1 ξ ω }
noncomputable def W3 : Submodule ℝ (Form 3) := Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ sp3sp1Subspace ∧ η = wedge1 ξ ω }
noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ
noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)
noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
def IsHomogeneousPolySymbol (deg : ℕ) (D : V → Q3 →ₗ[ℝ] Q3) : Prop := ∀ u v : Q3, ∃ p : MvPolynomial (Fin 28) ℝ, p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p
noncomputable def W4 : Submodule ℝ (Form 4) := Submodule.span ℝ {η | ∃ (x : V) (a : Form 3), a ∈ W3 ∧ η = wedge1 x a}
noncomputable def Q4 : Submodule ℝ (Form 4) := W4ᗮ
noncomputable def d3 (ξ : V) : Q3 →ₗ[ℝ] Q4 := (Q4.orthogonalProjectionOnto : Form 4 →ₗ[ℝ] Q4).comp ((wedge1 ξ).comp Q3.subtype)
def Gram3 (x : V) := (LinearMap.adjoint (d3 x)).comp (d3 x)
def Forward : Prop := ∀ x : V, x ≠ 0 → LinearMap.ker (d0 x) = ⊥ ∧ LinearMap.ker (d1 x) = LinearMap.range (d0 x) ∧ LinearMap.ker (d2 x) = LinearMap.range (d1 x) ∧ LinearMap.ker (d3 x) = LinearMap.range (d2 x)
def Gap : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖^2 * ‖ω‖^2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω
end
end F4Sp3Sp1InstantonComplex
