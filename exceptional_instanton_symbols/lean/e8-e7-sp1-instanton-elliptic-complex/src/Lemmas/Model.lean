import Mathlib
namespace E8E7Sp1InstantonComplex
noncomputable section
def pairs28 : List (ℕ × ℕ) := (List.range 8).flatMap fun a => ((List.range 8).filter (fun b => a < b)).map fun b => (a, b)
def pairOf (i : Fin 28) : ℕ × ℕ := pairs28.getD i.val (0, 1)
def canon35 : List (List ℕ) := (List.range 8).flatMap fun b => if 0 < b then (List.range 8).flatMap fun c => if b < c then ((List.range 8).filter (fun d => c < d)).map fun d => [0, b, c, d] else [] else []
def compList (s : List ℕ) := (List.range 8).filter fun x => !(s.contains x)
def invSign (s1 s2 : List ℕ) : ℤ := let inv := (s1.flatMap fun a => s2.filter fun b => b < a).length; if inv % 2 = 1 then -1 else 1
def sl8PairElem (a b : ℕ) (r c : Fin 28) : ℤ :=
  let (ci, cj) := pairOf c
  let p := [ci, cj]
  if !(p.contains b) || p.contains a then 0 else
    let pb := if ci = b then 0 else 1
    let other := if ci = b then cj else ci
    let pa := if a < other then 0 else 1
    let res := if a < other then (a, other) else (other, a)
    if res = pairOf r then (if (pb + pa) % 2 = 1 then -1 else 1) else 0
def e7BlockB (s : List ℕ) (r c : Fin 28) : ℤ :=
  let (ri, rj) := pairOf r
  let (ci, cj) := pairOf c
  if s.contains ri && s.contains rj && s.contains ci && s.contains cj && ri != ci && ri != cj && rj != ci && rj != cj then invSign [ri, rj] [ci, cj] else 0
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
    if rLow != cLow then (0, 0) else
      let idx := g.val - 7
      let (a, b) := pairs28.getD (idx / 2) (0, 1)
      let eab := sl8PairElem a b r28 c28
      let eba := sl8PairElem b a r28 c28
      if idx % 2 = 0 then (eab - eba, 0) else
        let v := eab + eba
        (0, if rLow then v else -v)
  else
    if rLow = cLow then (0, 0) else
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
def e7sp1Complex (g : Fin 136) (r c : Fin 112) : ℤ × ℤ :=
  let r56 : Fin 56 := ⟨r.val % 56, Nat.mod_lt _ (by decide)⟩
  let c56 : Fin 56 := ⟨c.val % 56, Nat.mod_lt _ (by decide)⟩
  let rs := r.val / 56
  let cs := c.val / 56
  if h : g.val < 133 then if rs = cs then e7Entry56 ⟨g.val, h⟩ r56 c56 else (0, 0)
  else if r56.val != c56.val then (0, 0)
  else if g.val = 133 then if rs = cs then (0, if rs = 0 then 1 else -1) else (0, 0)
  else if g.val = 134 then if rs = 0 ∧ cs = 1 then (1, 0) else if rs = 1 ∧ cs = 0 then (-1, 0) else (0, 0)
  else if rs != cs then (0, 1) else (0, 0)
def partner112 (i : Fin 56) : Fin 112 × ℤ := if h : i.val < 28 then (⟨84 + i.val, by omega⟩, 1) else (⟨56 + (i.val - 28), by omega⟩, -1)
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
  toFun ω := (EuclideanSpace.equiv (IncTuple (k + 1)) ℝ).symm fun t => ∑ j : Fin (k + 1), ((-1 : ℝ) ^ (j : ℕ)) * ξ (t.1 j) * ω ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum, mul_left_comm]
noncomputable def e7sp1Form (g : Fin 136) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (e7sp1Entry g (t.1 0) (t.1 1) : ℝ)
noncomputable def e7Form (g : Fin 133) : Form 2 := e7sp1Form ⟨g.val, by omega⟩
noncomputable def e7Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ (Set.range e7Form)
noncomputable def e7sp1Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ (Set.range e7sp1Form)
noncomputable def Q2 : Submodule ℝ (Form 2) := e7sp1Subspaceᗮ
noncomputable def W3_e7 : Submodule ℝ (Form 3) := Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ e7Subspace ∧ η = wedge1 ξ ω }
noncomputable def W3 : Submodule ℝ (Form 3) := Submodule.span ℝ { η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ e7sp1Subspace ∧ η = wedge1 ξ ω }
noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ
noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)
noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
def IsHomogeneousPolySymbol (deg : ℕ) (D : V → Q3 →ₗ[ℝ] Q3) : Prop := ∀ u v : Q3, ∃ p : MvPolynomial (Fin 112) ℝ, p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p
def W4 : Submodule ℝ (Form 4) := Submodule.span ℝ {η | ∃ (ξ : V) (ω : Form 3), ω ∈ W3 ∧ η = wedge1 ξ ω}
def Q4 : Submodule ℝ (Form 4) := W4ᗮ
def d3 (ξ : V) : Q3 →ₗ[ℝ] Q4 := (Q4.orthogonalProjectionOnto : Form 4 →ₗ[ℝ] Q4).comp ((wedge1 ξ).comp Q3.subtype)
def gram3 (ξ : V) := (LinearMap.adjoint (d3 ξ)).comp (d3 ξ)
def SymbolLinear : Prop := ∃ (A : V →ₗ[ℝ] (Form 1 →ₗ[ℝ] Q2)) (B : V →ₗ[ℝ] (Q2 →ₗ[ℝ] Q3)) (C : V →ₗ[ℝ] (Q3 →ₗ[ℝ] Q4)), (∀ x, A x = d1 x) ∧ (∀ x, B x = d2 x) ∧ (∀ x, C x = d3 x)
def ComplexInclusions : Prop := ∀ x : V, LinearMap.range (d0 x) ≤ LinearMap.ker (d1 x) ∧ LinearMap.range (d1 x) ≤ LinearMap.ker (d2 x) ∧ LinearMap.range (d2 x) ≤ LinearMap.ker (d3 x)
def ForwardExact : Prop := ∀ x : V, x ≠ 0 → LinearMap.ker (d0 x) = ⊥ ∧ LinearMap.ker (d1 x) = LinearMap.range (d0 x) ∧ LinearMap.ker (d2 x) = LinearMap.range (d1 x) ∧ LinearMap.ker (d3 x) = LinearMap.range (d2 x)
def RealBounds : Prop := ∀ x : V, x ≠ 0 → 1 ≤ Module.finrank ℝ (LinearMap.range (d0 x)) ∧ 111 ≤ Module.finrank ℝ (LinearMap.range (d1 x)) ∧ 5969 ≤ Module.finrank ℝ (LinearMap.range (d2 x)) ∧ 206831 ≤ Module.finrank ℝ (LinearMap.range (d3 x))
def RealDims : Prop := Module.finrank ℝ e7Subspace = 133 ∧ Module.finrank ℝ e7sp1Subspace = 136 ∧ Module.finrank ℝ Q2 = 6080 ∧ Module.finrank ℝ W3_e7 = 14896 ∧ Module.finrank ℝ W3 = 15120 ∧ Module.finrank ℝ Q3 = 212800
def GapStatement : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖ ^ 2 * ‖ω‖ ^ 2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω
def Doubled (D : V → Q3 →ₗ[ℝ] Q3) : Prop := ∀ x : V, x ≠ 0 → LinearMap.ker (d0 x) = ⊥ ∧ LinearMap.ker (d1 x) = LinearMap.range (d0 x) ∧ LinearMap.ker (d2 x) = LinearMap.range (d1 x) ∧ LinearMap.ker (D x) = LinearMap.range (d2 x) ∧ LinearMap.ker (LinearMap.adjoint (d2 x)) = LinearMap.range (D x) ∧ LinearMap.ker (LinearMap.adjoint (d1 x)) = LinearMap.range (LinearMap.adjoint (d2 x)) ∧ LinearMap.ker (LinearMap.adjoint (d0 x)) = LinearMap.range (LinearMap.adjoint (d1 x)) ∧ LinearMap.range (LinearMap.adjoint (d0 x)) = ⊤
theorem form_dimension (k : ℕ) : Module.finrank ℝ (Form k) = Nat.choose 112 k := by
  let e : IncTuple k ≃ {s : Finset (Fin 112) // s.card = k} := { toFun := fun t => ⟨Finset.univ.image t.val, by rw [Finset.card_image_of_injective _ t.2.injective]; simp⟩, invFun := fun s => ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩, left_inv := by intro t; apply Subtype.ext; symm; apply Finset.orderEmbOfFin_unique _ _ t.2; intro i; exact Finset.mem_image_of_mem _ (Finset.mem_univ _), right_inv := fun s => Subtype.ext (Finset.image_orderEmbOfFin_univ _ _) }
  rw [finrank_euclideanSpace, Fintype.card_congr e, Fintype.card_finset_len, Fintype.card_fin]
end
end E8E7Sp1InstantonComplex
