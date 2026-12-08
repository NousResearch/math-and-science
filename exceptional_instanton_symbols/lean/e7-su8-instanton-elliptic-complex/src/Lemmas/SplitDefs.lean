import Lemmas.Frozen
namespace E7Su8InstantonComplex
noncomputable section
abbrev CF (k : ℕ) := IncTuple k → ℂ
def cwedge {k : ℕ} (x : Fin 70 → ℂ) : CF k →ₗ[ℂ] CF (k+1) where
  toFun a t := ∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * x (t.val j) * a ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩
  map_add' u v := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := by ext; simp [Finset.mul_sum, mul_left_comm]
def sList (i : Fin 70) : List ℕ := let s := subsetOf ⟨i.val%35,by omega⟩; if i.val<35 then s else compList s
def rootPair (g : Fin 63) : ℕ × ℕ := let p := pairs28.getD ((g.val-7)%28) (0,1); if g.val<35 then p else (p.2,p.1)
def splitEntry (g : Fin 63) (i j : Fin 70) : ℤ :=
  let s := sList j; let t := sList i; let c := compList t
  let e : ℤ := if g.val < 7 then (if c=s then (if s.contains g.val then 1 else 0) - (if s.contains 7 then 1 else 0) else 0) else
    let (a,b) := rootPair g
    match replaceElem a b s with | some (v,k) => if v=c then k else 0 | none => 0
  wedge4Sign t c * e
def splitForm (g : Fin 63) (t : IncTuple 2) : ℂ := splitEntry g (t.val 0) (t.val 1)
def C2a := Submodule.span ℂ (Set.range splitForm)
def csucc {k : ℕ} (S : Submodule ℂ (CF k)) := ⨆ x : Fin 70 → ℂ, S.map (cwedge x)
def C3a := csucc (k:=2) C2a
def C4a := csucc (k:=3) C3a
def cRank {k : ℕ} (S : Submodule ℂ (CF (k+1))) (x : Fin 70 → ℂ) := Module.finrank ℂ (LinearMap.range (S.mkQ.comp (cwedge x)))
def erase {k : ℕ} (i : Fin 70) : CF k →ₗ[ℂ] CF k where
  toFun a t := if ∃ j, t.val j = i then 0 else a t
  map_add' a b := by ext t; by_cases h : ∃ j, t.val j = i <;> simp [h]
  map_smul' r a := by ext t; by_cases h : ∃ j, t.val j = i <;> simp [h]
def wt (i : Fin 70) : ℤ := ((sList i).map (fun a => (2 : ℤ)^a)).sum
def Graded {k : ℕ} (S : Submodule ℂ (CF k)) := ∀ a ∈ S, ∀ w : ℤ, (fun t : IncTuple k => if (∑ j, wt (t.val j))=w then a t else 0) ∈ S
theorem split_linear {k : ℕ} : ∃ T : (Fin 70 → ℂ) →ₗ[ℂ] (CF k →ₗ[ℂ] CF (k+1)), ∀ x, T x = cwedge x := by
  refine ⟨{toFun := fun x => cwedge x, map_add' := ?_, map_smul' := ?_}, fun _ => rfl⟩
  · intro x y; ext a t; simp [cwedge,mul_add,add_mul,Finset.sum_add_distrib]
  · intro r x; ext a t; simp [cwedge,Finset.mul_sum,mul_left_comm,mul_assoc]
end
end E7Su8InstantonComplex
