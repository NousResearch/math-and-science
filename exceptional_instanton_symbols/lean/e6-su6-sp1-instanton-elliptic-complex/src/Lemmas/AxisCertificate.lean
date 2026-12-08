import Lemmas.AxisData
namespace E6Su6Sp1InstantonComplex
private def gen0 : Fin 38 → Fin 38 := ![0,0,1,2,3,24,28,31,33,34,5,6,7,8,10,11,12,14,15,17,9,13,16,18,19,20,21,22,23,25,26,27,29,30,32,35,36,37]
private def gen1 : Fin 38 → Fin 38 := ![0,1,2,3,4,20,10,11,12,13,6,7,8,9,14,15,16,17,18,19,5,25,26,27,28,21,22,23,24,29,30,31,32,33,34,35,36,37]
private def gen2 : Fin 38 → Fin 38 := ![0,1,2,3,4,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,35,37,36]
def axisCombine {A : Type*} [AddCommGroup A] (q : Fin 3) (g : Fin 38) (f : Fin 38 → A) : A :=
  if q = 0 ∧ g = 0 then -(f 0 + f 1 + f 2 + f 3 + f 4) else if q = 1 ∧ g = 1 then f 0 + f 1 else
  let j := if q = 0 then gen0 g else if q = 1 then gen1 g else gen2 g
  if (q = 2 ∧ g.val < 36) ∨ (q ≠ 2 ∧ 36 ≤ g.val) ∨ (q = 1 ∧ g = 0) then -f j else f j
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem axis_certificate : ∀ (q : Fin 3) (g : Fin 38) (i j : Fin 40), i < j → axisSign q i * axisSign q j * axisSigned g (axisPerm q i) (axisPerm q j) = axisCombine q g (fun h => splitEntry h i j) := by
  intro q g; fin_cases q <;> fin_cases g <;> decide +kernel
end E6Su6Sp1InstantonComplex
