import Lemmas.FrozenForms
namespace Spin10InstantonComplex
noncomputable section
abbrev CF (k : ℕ) := IncTuple k → ℂ
abbrev CV := Fin 32 → ℂ
def cwedge (k : ℕ) (x : CV) : CF k →ₗ[ℂ] CF (k+1) where
  toFun w t := ∑ j : Fin (k+1), ((-1 : ℂ) ^ (j : ℕ)) * x (t.val j) * w ⟨t.val ∘ j.succAbove, t.property.comp (Fin.strictMono_succAbove j)⟩
  map_add' u v := by ext t; simp [mul_add, Finset.sum_add_distrib]
  map_smul' a u := by ext t; simp [Finset.mul_sum, mul_left_comm]
def splitCol (m n : Fin 10) (t : IncTuple 2) : ℂ :=
  let r := t.val 0
  let c := t.val 1
  let (b1, _, s1) := applyGamma n (evenBit5 ⟨c.val % 16, Nat.mod_lt _ (by decide)⟩)
  let (b2, _, s2) := applyGamma m b1
  if r.val < 16 ∧ 16 ≤ c.val ∧ r.val = (evenIdx16 b2).val then ((s1*s2 : ℤ) : ℂ) else 0
def splitJ (t : IncTuple 2) : ℂ := if (t.val 1).val = (t.val 0).val + 16 then 1 else 0
def splitTwo : Submodule ℂ (CF 2) := Submodule.span ℂ (Set.insert splitJ {v | ∃ m n : Fin 10, m < n ∧ v = splitCol m n})
def splitTail : (n : ℕ) → Submodule ℂ (CF (n+2))
  | 0 => splitTwo
  | n+1 => Submodule.span ℂ {z | ∃ (x : CV) (w : CF (n+2)), w ∈ splitTail n ∧ z = cwedge (n+2) x w}
def splitIdeal : (k : ℕ) → Submodule ℂ (CF k)
  | 0 => ⊥
  | 1 => ⊥
  | n+2 => splitTail n
def splitAug (k : ℕ) (x : CV) := splitIdeal (k+1) ⊔ LinearMap.range (cwedge k x)
def splitGrow (k : ℕ) (x : CV) := Module.finrank ℂ (splitAug k x) - Module.finrank ℂ (splitIdeal (k+1))
def axis (a : Fin 32) : CV := Pi.single a 1
def splitWeight (a : Fin 32) (p : Fin 5) : Bool := ((evenBit5 ⟨a.val%16,Nat.mod_lt _ (by decide)⟩).testBit p.val) ^^ decide (16 ≤ a.val)
def symbolTarget (k : Fin 4) : ℕ := ![1,31,419,3101] k
def quotientTarget (k : Fin 4) : ℕ := ![32,450,3520,15157] k
def deletedTarget (k : Fin 4) : ℕ := ![31,419,3101,12056] k
set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem split_weight_injective : Function.Injective splitWeight := by
  have h : ∀ a b : Fin 32, (∀ p : Fin 5, splitWeight a p = splitWeight b p) → a = b := by decide
  exact fun a b e => h a b (congrFun e)
end
end Spin10InstantonComplex
