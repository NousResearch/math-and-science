import Lemmas.SplitRankMatrix
import Lemmas.WeightGammaCert
namespace Spin10InstantonComplex

def delWord (g : SG) (c : Fin 32) : Fin 32 × ℤ :=
  g.elim (⟨c.val % 16, by omega⟩,1) (fun p => gammaWord p.val.1 p.val.2 c)
def delMate (g : SG) (c : Fin 32) : Fin 32 :=
  if c.val < 16 then (delWord g c).1 + 16 else (delWord g c).1
def delCoef (g : SG) (c : Fin 32) : ℤ :=
  if c.val < 16 then -(delWord g (delMate g c)).2 else (delWord g c).2
def delEntry (g : SG) (r c : Fin 32) : ℤ := if r = delMate g c then delCoef g c else 0
def delProfile (g : SG) : Fin 32 := match g with
  | none => 16
  | some p => ((![![16,31,15,30,14,28,12,24,8,16], ![31,16,16,1,17,3,19,7,23,15], ![15,16,16,17,1,19,3,23,7,31], ![30,1,17,16,16,2,18,6,22,14], ![14,17,1,16,16,18,2,22,6,30], ![28,3,19,2,18,16,16,4,20,12], ![12,19,3,18,2,16,16,20,4,28], ![24,7,23,6,22,4,20,16,16,8], ![8,23,7,22,6,20,4,16,16,24], ![16,15,31,14,30,12,28,8,24,16]] : Fin 10 → Fin 10 → Fin 32) p.val.1) p.val.2
def delChar (m x : Fin 32) : ℤ := if popcount5 (m.val &&& x.val) % 2 = 0 then 1 else -1
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000
theorem delMate_props : ∀ (g : SG) (c : Fin 32), delMate g (delMate g c) = c ∧ delCoef g (delMate g c) = -delCoef g c ∧ delMate g c ≠ c ∧ (delWord g c).1.val < 16 ∧ (c.val < 16 → 16 ≤ (delMate g c).val) := by decide
theorem delXor_profile : ∀ (g : SG) (c : Fin 32), delMate g c = (c ^^^ delMate g 0) ∧ delCoef g c = delChar (delProfile g) c * delCoef g 0 := by decide
end Spin10InstantonComplex
