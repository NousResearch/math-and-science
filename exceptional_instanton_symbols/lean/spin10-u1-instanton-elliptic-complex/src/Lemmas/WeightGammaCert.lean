import Lemmas.SplitGamma
namespace Spin10InstantonComplex

def bitFactor (p : Fin 5) (b : Bool) (a : Fin 32) : ℤ := if splitWeight a p = b then 2 else 1

def bitActive (m n : Fin 10) (p : Fin 5) : Bool := decide (m.val / 2 = p.val) ^^ decide (n.val / 2 = p.val)

def bitPartner (m n : Fin 10) (p : Fin 5) : Fin 10 := if bitActive m n p && decide (m.val / 2 = p.val) then ⟨(m.val ^^^ 1) % 10, Nat.mod_lt _ (by decide)⟩ else m

def bitAlpha (m n : Fin 10) (p : Fin 5) : ℤ := if bitActive m n p then 5 else 4

def bitBeta (m n : Fin 10) (p : Fin 5) (b : Bool) : ℤ := if bitActive m n p then (if b then 3 else -3) else 0

def gammaWord (m n : Fin 10) (c : Fin 32) : Fin 32 × ℤ :=
  let (b1, _, s1) := applyGamma n (evenBit5 ⟨c.val % 16, Nat.mod_lt _ (by decide)⟩)
  let (b2, _, s2) := applyGamma m b1
  (⟨(evenIdx16 b2).val, by have := (evenIdx16 b2).isLt; omega⟩,s1*s2)

theorem splitCol_word (m n : Fin 10) (t : IncTuple 2) : splitCol m n t = if (t.val 0).val < 16 ∧ 16 ≤ (t.val 1).val ∧ t.val 0 = (gammaWord m n (t.val 1)).1 then ((gammaWord m n (t.val 1)).2 : ℂ) else 0 := by
  simp only [splitCol, gammaWord, Fin.ext_iff]

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem bitPartner_order : ∀ m n : Fin 10, m < n → ∀ p : Fin 5, bitPartner m n p < bitPartner n m p := by decide

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 20000 in
theorem bitJ_cert : ∀ (r c : Fin 32), c.val = r.val + 16 → ∀ (p : Fin 5) (b : Bool), bitFactor p b r * bitFactor p b c = 2 := by decide

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem bitGamma_cert : ∀ (m n : Fin 10), m < n → ∀ (c : Fin 32), 16 ≤ c.val → ∀ p : Fin 5, let v := gammaWord m n c; let v' := gammaWord (bitPartner m n p) (bitPartner n m p) c; v.1 = v'.1 ∧ ∀ b : Bool, 2 * bitFactor p b v.1 * bitFactor p b c * v.2 = bitAlpha m n p * v.2 + bitBeta m n p b * v'.2 := by decide
end Spin10InstantonComplex
