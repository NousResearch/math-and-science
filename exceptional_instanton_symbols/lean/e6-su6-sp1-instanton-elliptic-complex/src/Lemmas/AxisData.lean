import Lemmas.SplitDefs
namespace E6Su6Sp1InstantonComplex
private def p0 : Fin 20 → Fin 20 := ![10,11,12,0,13,14,1,15,2,3,16,17,4,18,5,6,19,7,8,9]
private def p1 : Fin 20 → Fin 20 := ![0,1,2,3,10,11,12,13,14,15,4,5,6,7,8,9,16,17,18,19]
def axisPerm (q : Fin 3) (i : Fin 40) : Fin 40 := ⟨(if q=2 then (if i.val<20 then 20 else 0) else (if i.val<20 then 0 else 20)) + (if q=2 then ix20 i else if q=0 then p0 (ix20 i) else p1 (ix20 i)).val, by split_ifs <;> omega⟩
def axisSign (q : Fin 3) (i : Fin 40) : ℤ := if q=1 ∧ (ix20 i).val<4 then -1 else 1
def axisSigned (g : Fin 38) (i j : Fin 40) : ℤ := if i < j then splitEntry g i j else if j < i then -splitEntry g j i else 0
private def path20 : Fin 20 → List (Fin 3) := ![[],[0,0,0,0,1,0,0],[0,1,0,0,0,0],[0,0,0,0,0],[0,1],[0,1,0,0,0,1,0],[0,0,0,0,1,0],[0,1,0,1],[0,1,0,0,0],[0,0,0,0],[0],[0,0,0,0,1,0,0,0],[0,0,0,0,1,0,1],[0,1,0],[0,1,0,0,0,1],[0,0,0,0,1],[0,0],[0,0,0,0,1,0,0,0,0],[0,1,0,0],[0,0,0]]
private def axisPath (i : Fin 40) : List (Fin 3) := path20 (ix20 i) ++ (if i.val<20 then [] else [2])
private def walk (i : Fin 40) (l : List (Fin 3)) := l.foldl (fun j q => axisPerm q j) i
private lemma path_ok : ∀ i : Fin 40, walk 0 (axisPath i) = i := by decide +kernel
theorem axis_orbit (P : Fin 40 → Prop) (h0 : P 0) (h : ∀ q i, P i → P (axisPerm q i)) : ∀ i, P i := by
  have hw (l : List (Fin 3)) (i : Fin 40) (hi : P i) : P (walk i l) := by
    induction l generalizing i with
    | nil => exact hi
    | cons q l ih => exact ih _ (h q i hi)
  intro i; rw [←path_ok i]; exact hw _ _ h0
end E6Su6Sp1InstantonComplex
