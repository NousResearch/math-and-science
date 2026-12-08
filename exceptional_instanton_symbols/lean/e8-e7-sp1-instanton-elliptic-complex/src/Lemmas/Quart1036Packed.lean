import Lemmas.Quart1036Rows
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def raw : List Nat := eval% R.map Chunks.encRow
def RR := raw.map (Chunks.unRow 64)
def sliceOk (i n : Nat) := ((R.drop i).take n == (RR.drop i).take n)
lemma splice {i m n : Nat} (h : sliceOk i m = true) (h' : sliceOk (i+m) n = true) : sliceOk i (m+n) = true := by
  simp only [sliceOk,beq_iff_eq] at *; rw [List.take_add,List.take_add (l:=RR.drop i),List.drop_drop,List.drop_drop,h,h']
lemma mat : R = RR := by
  have p : ∀ i : Fin 17, sliceOk (64*i.val) 64 = true := by
    intro j; fin_cases j <;> decide +kernel
  have allv (j : Nat) (hj : j ≤ 17) : sliceOk 0 (64*j) = true := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.mul_succ]; exact splice (ih (by omega)) (by simpa only [Nat.zero_add] using p ⟨j,by omega⟩)
  have he := beq_iff_eq.mp (allv 17 (by decide))
  change R.take 1088 = RR.take 1088 at he
  rw [List.take_of_length_le (by rw [rowlen]; decide : R.length ≤ 1088),List.take_of_length_le (by decide +kernel : RR.length ≤ 1088)] at he
  exact he
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q1036
