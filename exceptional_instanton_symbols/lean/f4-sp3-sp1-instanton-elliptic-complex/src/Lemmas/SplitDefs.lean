import Lemmas.Frozen
namespace F4Sp3Sp1InstantonComplex
noncomputable section
abbrev CF (k : ℕ) := IncTuple k → ℂ
def cwedge {k : ℕ} (x : Fin 28 → ℂ) : CF k →ₗ[ℂ] CF (k+1) where
  toFun a t := ∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * x (t.val j) * a ⟨t.val ∘ j.succAbove, t.property.comp (Fin.strictMono_succAbove j)⟩
  map_add' u v := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := by ext; simp [Finset.mul_sum, mul_left_comm]
def unprim (t : Fin 20) (c : Fin 14) : ℤ := if c.val < 8 then (if tripleOf t = (c.val / 4, 2 + c.val / 2 % 2, 4 + c.val % 2) then 1 else 0) else
  let k := c.val-8
  let (p,q,r,s) := if k<2 then (2,3,4,5) else if k<4 then (0,1,4,5) else (0,1,2,3)
  wedgeSign3 k p q (tripleOf t) - wedgeSign3 k r s (tripleOf t)
def restrict14 (M : Fin 20 → Fin 20 → ℤ) (i j : Fin 14) : ℤ := ∑ a, ∑ b, unprim a i * M a b * unprim b j
def ix14 (i : Fin 28) : Fin 14 := ⟨i.val%14, Nat.mod_lt _ (by decide)⟩
def splitEntry (g : Fin 24) (i j : Fin 28) : ℤ := if h : g.val < 21 then
  if i.val < 14 ∧ 14 ≤ j.val then restrict14 (fun a b => (sp3Lift20 ⟨g.val,h⟩ a b).1 + (sp3Lift20 ⟨g.val,h⟩ a b).2) (ix14 i) (ix14 j) else 0
  else if g.val = 21 then if i.val < 14 ∧ j.val = i.val+14 then (if i.val<8 then 1 else 2) else 0
  else if (g.val = 22 ∧ j.val < 14) ∨ (g.val = 23 ∧ 14 ≤ i.val) then restrict14 quatJ20 (ix14 i) (ix14 j) else 0
def splitForm (g : Fin 24) (t : IncTuple 2) : ℂ := splitEntry g (t.val 0) (t.val 1)
def C2s := Submodule.span ℂ (Set.range (fun g : Fin 21 => splitForm ⟨g.val,by omega⟩))
def C2a := Submodule.span ℂ (Set.range splitForm)
def csucc {k : ℕ} (S : Submodule ℂ (CF k)) := ⨆ x : Fin 28 → ℂ, S.map (cwedge x)
def C3a := csucc (k:=2) C2a
def C4a := csucc (k:=3) C3a
def cRank {k : ℕ} (S : Submodule ℂ (CF (k+1))) (x : Fin 28 → ℂ) := Module.finrank ℂ (LinearMap.range (S.mkQ.comp (cwedge x)))
def erase {k : ℕ} (i : Fin 28) : CF k →ₗ[ℂ] CF k where
  toFun a t := if ∃ j, t.val j = i then 0 else a t
  map_add' a b := by ext t; by_cases h : ∃ j, t.val j = i <;> simp [h]
  map_smul' r a := by ext t; by_cases h : ∃ j, t.val j = i <;> simp [h]
def wt (i : Fin 28) : ℤ := (if i.val < 14 then 1 else -1) * (![85,53,77,45,83,51,75,43,65,63,68,60,80,48] : Fin 14 → ℤ) (ix14 i)
def Graded {k : ℕ} (S : Submodule ℂ (CF k)) := ∀ a ∈ S, ∀ w : ℤ, (fun t : IncTuple k => if (∑ j, wt (t.val j)) = w then a t else 0) ∈ S
end
end F4Sp3Sp1InstantonComplex
