import Lemmas.SplitPairRows
namespace F4Sp3Sp1InstantonComplex.RelQ
abbrev U := Fin 28
abbrev G := Fin 24
abbrev S := Fin 3
def permTab (s : S) : Array ℕ := match s.val with
 | 0 => #[4,5,6,7,0,1,2,3,9,8,10,11,12,13,18,19,20,21,14,15,16,17,23,22,24,25,26,27]
 | 1 => #[0,4,1,5,2,6,3,7,10,11,12,13,8,9,14,18,15,19,16,20,17,21,24,25,26,27,22,23]
 | _ => #[14,15,16,17,18,19,20,21,22,23,24,25,26,27,0,1,2,3,4,5,6,7,8,9,10,11,12,13]
def P (s : S) (i : U) : U := Fin.ofNat 28 ((permTab s).getD i.val 0)
def sign (s : S) (i : U) : ℤ := let a := i.val % 14; if (s=0 ∧ ((4 ≤ a ∧ a < 8) ∨ a=9)) ∨ (s=1 ∧ 8 ≤ a ∧ a < 12) then -1 else 1
def genTab (s : S) : Array ℤ := match s.val with
 | 0 => #[-1,2,-3,4,5,6,7,8,9,12,-13,-10,11,16,-17,-14,15,18,19,20,21,22,23,24]
 | 1 => #[7,8,9,1,2,3,4,5,6,-14,15,16,17,-18,19,20,21,10,11,12,13,22,23,24]
 | _ => #[-1,2,-3,-4,5,-6,-7,8,-9,10,-11,12,-13,14,-15,16,-17,18,-19,20,-21,-22,24,23]
def permG (s : S) (g : G) : G := Fin.ofNat 24 (((genTab s).getD g.val 1).natAbs-1)
def signG (s : S) (g : G) := ((genTab s).getD g.val 1).sign
def skew (g : G) (i j : U) : ℤ := if i < j then ZRows.val (C3Sparse.pairs g) (i,j) else if j < i then -ZRows.val (C3Sparse.pairs g) (j,i) else 0
def rep (i : U) : U := if i.val%14 < 8 then 21 else 27
def path (i : U) : List S := (#[[0,1,0,1,0,2],[0,1,0,2],[0,1,1,0,2],[0,2],[0,1,0,1,2],[0,1,2],[0,1,1,2],[2],[1,0,2],[1,2],[1,0,1,2],[1,1,2],[1,0,1,1,2],[2],[0,1,0,1,0],[0,1,0],[0,1,1,0],[0],[0,1,0,1],[0,1],[0,1,1],[],[1,0],[1],[1,0,1],[1,1],[1,0,1,1],[]] : Array (List S)).getD i.val []
theorem path_ok : ∀ i : U,(path i).foldl (fun j s => P s j) (rep i) = i := by decide +kernel
theorem pinj (s : S) : Function.Injective (P s) := by change ∀ ⦃i j : U⦄, P s i = P s j → i=j; revert s; decide +kernel
end F4Sp3Sp1InstantonComplex.RelQ
