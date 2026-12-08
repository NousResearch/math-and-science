import Lemmas.Quart1036RankNullity
import Lemmas.QuartLargeData
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def w := 13619756937612
def ids : Array Nat := eval% ((MP.aids false w).map Large.idCode).toArray
def idRow (c : Nat) := let (g,a,b) := Large.decode c; MP.ar4 false g a b
def R := ids.toList.map idRow
theorem src : MP.rows false w = R := by
  unfold MP.rows R
  have h : MP.aids false w = ids.toList.map Large.decode := by decide +kernel
  rw [h,List.map_map]; rfl
def az (i : Nat) := (ids[i]?).elim [] idRow
lemma az_eq (i : Nat) : az i = Dep.item R i := by simp [az,Dep.item,R,List.getElem?_map,Array.getElem?_toList]; cases ids[i]? <;> rfl
def acc : Row → Std.TreeMap Nat ℤ
| [] => ∅
| (i,v)::xs => Dep.accRow v (az i) (acc xs)
lemma acc_eq (r : Row) : acc r = Dep.acc R r := by induction r with | nil => rfl | cons p r ih => simp [acc,Dep.acc,ih,az_eq]
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull
