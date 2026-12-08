import Mathlib
namespace E6Su6Sp1InstantonComplex
noncomputable section
def triples20 : List (ℕ × ℕ × ℕ) := [(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),(1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]
def tripleOf (t : Fin 20) : ℕ × ℕ × ℕ := triples20.getD t.val (0,1,2)
def wedgeSign3 (a b c : ℕ) (t : ℕ × ℕ × ℕ) : ℤ :=
  let (i,j,k) := t
  if (a,b,c) = (i,j,k) ∨ (a,b,c) = (j,k,i) ∨ (a,b,c) = (k,i,j) then 1
  else if (a,b,c) = (i,k,j) ∨ (a,b,c) = (j,i,k) ∨ (a,b,c) = (k,j,i) then -1 else 0
def pairs15 : List (ℕ × ℕ) := [(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]
def su6Gen6 (g : Fin 35) (r c : Fin 6) : ℤ × ℤ :=
  let rv := r.val; let cv := c.val
  if g.val < 5 then
    let a := g.val
    (0,(if rv = a ∧ cv = a then 1 else 0) - (if rv = a+1 ∧ cv = a+1 then 1 else 0))
  else if g.val < 20 then
    let (a,b) := pairs15.getD (g.val-5) (0,1)
    ((if rv = a ∧ cv = b then 1 else 0) - (if rv = b ∧ cv = a then 1 else 0),0)
  else
    let (a,b) := pairs15.getD (g.val-20) (0,1)
    (0,(if rv = a ∧ cv = b then 1 else 0) + (if rv = b ∧ cv = a then 1 else 0))
def su6Lift20 (g : Fin 35) (tOut tIn : Fin 20) : ℤ × ℤ :=
  let (i,j,k) := tripleOf tIn
  let trOut := tripleOf tOut
  let term (pos : Fin 3) : ℤ × ℤ :=
    let ic : Fin 6 := match pos with
      | ⟨0,_⟩ => ⟨i%6,Nat.mod_lt _ (by decide)⟩
      | ⟨1,_⟩ => ⟨j%6,Nat.mod_lt _ (by decide)⟩
      | ⟨2,_⟩ => ⟨k%6,Nat.mod_lt _ (by decide)⟩
    ∑ m : Fin 6,
      let (vr,vi) := su6Gen6 g m ic
      let s : ℤ := match pos with
        | ⟨0,_⟩ => wedgeSign3 m.val j k trOut
        | ⟨1,_⟩ => wedgeSign3 i m.val k trOut
        | ⟨2,_⟩ => wedgeSign3 i j m.val trOut
      (s*vr,s*vi)
  let t0 := term 0; let t1 := term 1; let t2 := term 2
  (t0.1+t1.1+t2.1,t0.2+t1.2+t2.2)
def su6Entry (g : Fin 35) (r c : Fin 40) : ℤ :=
  let r0 : Fin 20 := ⟨r.val%20,Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 20 := ⟨c.val%20,Nat.mod_lt _ (by decide)⟩
  let (lr,li) := su6Lift20 g r0 c0
  if (r.val < 20) ∧ (c.val < 20) then lr
  else if (r.val < 20) ∧ !(c.val < 20) then -li
  else if !(r.val < 20) ∧ (c.val < 20) then li else lr
def hodgeJ20 (tOut tIn : Fin 20) : ℤ :=
  let (i,j,k) := tripleOf tIn
  let (l,m,n) := tripleOf tOut
  let xs : List ℕ := [i,j,k,l,m,n]
  if xs.Nodup then
    let invs : ℕ := ((if i > j then 1 else 0)+(if i > k then 1 else 0)+(if i > l then 1 else 0)+(if i > m then 1 else 0)+(if i > n then 1 else 0)) + ((if j > k then 1 else 0)+(if j > l then 1 else 0)+(if j > m then 1 else 0)+(if j > n then 1 else 0)) + ((if k > l then 1 else 0)+(if k > m then 1 else 0)+(if k > n then 1 else 0)) + ((if l > m then 1 else 0)+(if l > n then 1 else 0)) + (if m > n then 1 else 0)
    if invs%2 = 0 then 1 else -1 else 0
def sp1Entry (q : Fin 3) (r c : Fin 40) : ℤ :=
  let r0 : Fin 20 := ⟨r.val%20,Nat.mod_lt _ (by decide)⟩
  let c0 : Fin 20 := ⟨c.val%20,Nat.mod_lt _ (by decide)⟩
  match q with
  | ⟨0,_⟩ => if r0 = c0 then if !(r.val < 20) ∧ (c.val < 20) then 1 else if (r.val < 20) ∧ !(c.val < 20) then -1 else 0 else 0
  | ⟨1,_⟩ => let v := hodgeJ20 r0 c0; if (r.val < 20) ∧ (c.val < 20) then v else if !(r.val < 20) ∧ !(c.val < 20) then -v else 0
  | ⟨2,_⟩ => let v := hodgeJ20 r0 c0; if !(r.val < 20) ∧ (c.val < 20) then v else if (r.val < 20) ∧ !(c.val < 20) then v else 0
abbrev V := EuclideanSpace ℝ (Fin 40)
abbrev IncTuple (k : ℕ) := {t : Fin k → Fin 40 // StrictMono t}
abbrev Form (k : ℕ) := EuclideanSpace ℝ (IncTuple k)
noncomputable def wedge1 {k : ℕ} (ξ : V) : Form k →ₗ[ℝ] Form (k+1) where
  toFun ω := (EuclideanSpace.equiv (IncTuple (k+1)) ℝ).symm fun t => ∑ j : Fin (k+1), ((-1 : ℝ)^(j : ℕ))*ξ (t.1 j)*ω ⟨t.1 ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' ω₁ ω₂ := by ext t; simp [Finset.sum_add_distrib, mul_add]
  map_smul' r ω := by ext t; simp [Finset.mul_sum,mul_left_comm]
noncomputable def su6Form (g : Fin 35) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (su6Entry g (t.1 0) (t.1 1) : ℝ)
noncomputable def sp1Form (q : Fin 3) : Form 2 := (EuclideanSpace.equiv (IncTuple 2) ℝ).symm fun t => (sp1Entry q (t.1 0) (t.1 1) : ℝ)
noncomputable def su6Subspace : Submodule ℝ (Form 2) := Submodule.span ℝ (Set.range su6Form)
noncomputable def su6sp1Subspace : Submodule ℝ (Form 2) := su6Subspace ⊔ Submodule.span ℝ (Set.range sp1Form)
noncomputable def Q2 : Submodule ℝ (Form 2) := su6sp1Subspaceᗮ
noncomputable def W3_su6 : Submodule ℝ (Form 3) := Submodule.span ℝ {η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ su6Subspace ∧ η = wedge1 ξ ω}
noncomputable def W3 : Submodule ℝ (Form 3) := Submodule.span ℝ {η : Form 3 | ∃ (ξ : V) (ω : Form 2), ω ∈ su6sp1Subspace ∧ η = wedge1 ξ ω}
noncomputable def Q3 : Submodule ℝ (Form 3) := W3ᗮ
noncomputable def d0 (ξ : V) : Form 0 →ₗ[ℝ] Form 1 := wedge1 ξ
noncomputable def d1 (ξ : V) : Form 1 →ₗ[ℝ] Q2 := (Q2.orthogonalProjectionOnto : Form 2 →ₗ[ℝ] Q2).comp (wedge1 ξ)
noncomputable def d2 (ξ : V) : Q2 →ₗ[ℝ] Q3 := (Q3.orthogonalProjectionOnto : Form 3 →ₗ[ℝ] Q3).comp ((wedge1 ξ).comp Q2.subtype)
noncomputable def L2 (ξ : V) : Q2 →ₗ[ℝ] Q2 := (LinearMap.adjoint (d2 ξ)).comp (d2 ξ)
def IsHomogeneousPolySymbol (deg : ℕ) (D : V → Q3 →ₗ[ℝ] Q3) : Prop := ∀ u v : Q3, ∃ p : MvPolynomial (Fin 40) ℝ, p.IsHomogeneous deg ∧ ∀ ξ : V, @inner ℝ Q3 _ (D ξ u) v = MvPolynomial.eval (fun i => ξ i) p
noncomputable def W4 : Submodule ℝ (Form 4) := Submodule.span ℝ {η | ∃ (x : V) (a : Form 3), a ∈ W3 ∧ η = wedge1 x a}
noncomputable def Q4 : Submodule ℝ (Form 4) := W4ᗮ
noncomputable def d3 (ξ : V) : Q3 →ₗ[ℝ] Q4 := (Q4.orthogonalProjectionOnto : Form 4 →ₗ[ℝ] Q4).comp ((wedge1 ξ).comp Q3.subtype)
def Gram3 (x : V) := (LinearMap.adjoint (d3 x)).comp (d3 x)
def Forward : Prop := ∀ x : V, x ≠ 0 → LinearMap.ker (d0 x) = ⊥ ∧ LinearMap.ker (d1 x) = LinearMap.range (d0 x) ∧ LinearMap.ker (d2 x) = LinearMap.range (d1 x) ∧ LinearMap.ker (d3 x) = LinearMap.range (d2 x)
def Gap : Prop := ∃ c : ℝ, 0 < c ∧ ∀ (ξ : V) (ω : Q2), ω ∈ (LinearMap.range (d1 ξ))ᗮ → c * ‖ξ‖^2 * ‖ω‖^2 ≤ @inner ℝ Q2 _ (L2 ξ ω) ω
theorem wedge_linear {k : ℕ} : ∃ T : V →ₗ[ℝ] (Form k →ₗ[ℝ] Form (k+1)), ∀ x, T x = wedge1 x := by
  refine ⟨{ toFun := fun x => wedge1 x, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro x y; ext a t; simp [wedge1, add_mul, mul_add, Finset.sum_add_distrib]
  · intro r x; ext a t; simp [wedge1, Finset.mul_sum, mul_assoc, mul_left_comm]
end
end E6Su6Sp1InstantonComplex
