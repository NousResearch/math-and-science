import Lemmas.Frozen
namespace E6Su6Sp1InstantonComplex
noncomputable section
abbrev CF (k : ℕ) := IncTuple k → ℂ
def cwedge {k : ℕ} (x : Fin 40 → ℂ) : CF k →ₗ[ℂ] CF (k+1) where
  toFun a t := ∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * x (t.val j) * a ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩
  map_add' u v := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := by ext; simp [Finset.mul_sum, mul_left_comm]
def ix20 (i : Fin 40) : Fin 20 := ⟨i.val%20,Nat.mod_lt _ (by decide)⟩
def subEnt (a b : ℕ) (r s : Fin 20) : ℤ :=
  let (i,j,k) := tripleOf s
  (if i=b then wedgeSign3 a j k (tripleOf r) else 0) + (if j=b then wedgeSign3 i a k (tripleOf r) else 0) + (if k=b then wedgeSign3 i j a (tripleOf r) else 0)
def splitEntry (g : Fin 38) (i j : Fin 40) : ℤ :=
  let r := ix20 i; let s := ix20 j
  if g.val < 36 then
    if i.val < 20 ∧ 20 ≤ j.val then
      if g.val < 5 then subEnt g.val g.val r s - subEnt (g.val+1) (g.val+1) r s
      else if g.val < 35 then
        let (a,b) := pairs15.getD ((g.val-5)%15) (0,1)
        if g.val < 20 then subEnt a b r s else subEnt b a r s
      else if r=s then 1 else 0
    else 0
  else if (g.val = 36 ∧ j.val < 20) ∨ (g.val = 37 ∧ 20 ≤ i.val) then hodgeJ20 r s else 0
def splitForm (g : Fin 38) (t : IncTuple 2) : ℂ := splitEntry g (t.val 0) (t.val 1)
def C2s := Submodule.span ℂ (Set.range (fun g : Fin 35 => splitForm ⟨g.val,by omega⟩))
def C2a := Submodule.span ℂ (Set.range splitForm)
def csucc {k : ℕ} (S : Submodule ℂ (CF k)) := ⨆ x : Fin 40 → ℂ, S.map (cwedge x)
def C3a := csucc (k:=2) C2a
def C4a := csucc (k:=3) C3a
def cRank {k : ℕ} (S : Submodule ℂ (CF (k+1))) (x : Fin 40 → ℂ) := Module.finrank ℂ (LinearMap.range (S.mkQ.comp (cwedge x)))
def erase {k : ℕ} (i : Fin 40) : CF k →ₗ[ℂ] CF k where
  toFun a t := if ∃ j, t.val j = i then 0 else a t
  map_add' a b := by ext t; by_cases h : ∃ j, t.val j = i <;> simp [h]
  map_smul' r a := by ext t; by_cases h : ∃ j, t.val j = i <;> simp [h]
def wt (i : Fin 40) : ℤ :=
  let (a,b,c) := tripleOf (ix20 i)
  (if i.val<20 then 1 else -1) * (64 + 2^a + 2^b + 2^c)
def Graded {k : ℕ} (S : Submodule ℂ (CF k)) := ∀ a ∈ S, ∀ w : ℤ, (fun t : IncTuple k => if (∑ j, wt (t.val j))=w then a t else 0) ∈ S
theorem split_linear {k : ℕ} : ∃ T : (Fin 40 → ℂ) →ₗ[ℂ] (CF k →ₗ[ℂ] CF (k+1)), ∀ x, T x = cwedge x := by
  refine ⟨{toFun := fun x => cwedge x, map_add' := ?_, map_smul' := ?_}, fun _ => rfl⟩
  · intro x y; ext a t; simp [cwedge,mul_add,add_mul,Finset.sum_add_distrib]
  · intro r x; ext a t; simp [cwedge,Finset.mul_sum,mul_left_comm,mul_assoc]
end
end E6Su6Sp1InstantonComplex
