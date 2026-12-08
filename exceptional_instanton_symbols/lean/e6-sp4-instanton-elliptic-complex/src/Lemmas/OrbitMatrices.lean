import Lemmas.OrbitActionBridge
import Mathlib.Tactic.Eval
namespace E6Sp4InstantonComplex
abbrev OrbitList := List (Fin 42 × ℤ)
private def flip8 (mask i x : ℕ) (inv : Bool) : List (ℕ × ℤ) := if mask / 2^i % 2 = 0 then [(x,1)] else [(x ^^^ 1,(if x%2=0 then (1:ℤ) else -1)*(if inv then -1 else 1))]
private def shear8 (a b x : ℕ) (inv : Bool) : List (ℕ × ℤ) := if x=2*a then [(x,1),(2*b+1,if inv then -1 else 1)] else if x=2*b then [(x,1),(2*a+1,if inv then -1 else 1)] else [(x,1)]
def orbit8 (m : Fin 42) (inv : Bool) (x : ℕ) : List (ℕ × ℤ) := Id.run do
  let i := x/2
  if m.val < 16 then return flip8 m.val i x inv
  if m.val < 40 then
    let n := m.val - 16
    let (a,b) := blkPairs6.getD (n/4) (0,1)
    let r := (List.range 4).filter (fun k => k != a && k != b)
    if i = a || i = b then return shear8 a b x inv
    return flip8 n (if i=r.getD 0 0 then 0 else 1) x inv
  return shear8 i (i ^^^ (if m.val=40 then 1 else 2)) x inv
private def prodWords (f : ℕ → List (ℕ × ℤ)) : List ℕ → List (List ℕ × ℤ)
  | [] => [([],1)]
  | a::r => (f a).flatMap fun (b,c) => (prodWords f r).map fun (t,h) => (b::t,c*h)
private def wsign : List ℕ → ℤ
  | [] => 1
  | a::r => wedge4Sign [a] r * wsign r
private def pushCol (m : Fin 42) (inv : Bool) (i : Fin 42) : List (List ℕ × ℤ) := (sCol i).flatMap fun (s,h) => ((prodWords (orbit8 m inv) s).filter fun p => p.1.Nodup).map fun (t,c) => (t.insertionSort (· ≤ ·),c*h*wsign t)
private def projectCol (l : List (List ℕ × ℤ)) : OrbitList := (List.finRange 42).filterMap fun i =>
  let s := sCol i
  let n := (s.map fun p => p.2*p.2).sum
  let c := 2*(s.map fun p => p.2*orbitCoeff l p.1).sum / n
  if c=0 then none else some (i,c)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def tables : List (List (List OrbitList)) := eval% [false,true].map fun inv => List.ofFn fun m => List.ofFn fun i => projectCol (pushCol m inv i)
def orbitMat (m : Fin 42) (inv : Bool) (i : Fin 42) : OrbitList := (((tables.getD (if inv then 1 else 0) []).getD m.val []).getD i.val [])
theorem orbit_action_axis (m : Fin 42) : orbitMat m false 0 = orbitColumn m := by fin_cases m <;> decide +kernel
end E6Sp4InstantonComplex
