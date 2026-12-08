import Lemmas.QuartZeroDeletedData
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Ternary
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def forcePair (a b : Nat) : V3 := match a with
| 0 => match b with | 0 => (0,0) | j+1 => (0,j+1)
| i+1 => match b with | 0 => (i+1,0) | j+1 => (i+1,j+1)
lemma forceEq (a b : Nat) : forcePair a b = (a,b) := by cases a <;> cases b <;> rfl
def extend (q v : V3) := let x := plus q v; forcePair x.1 x.2
def imageS (q : Nat → V3) : Row → V3
| [] => (0,0)
| (k,v)::r => match imageS q r with
  | (a,b) => if v%3 = 1 then extend (q k) (a,b) else if v%3 = 2 then extend (q k).swap (a,b) else (a,b)
lemma imageS_eq (q : Nat → V3) (r : Row) : imageS q r = image q r := by
  induction r with
  | nil => rfl
  | cons p r ih => rcases p with ⟨k,v⟩; rw [imageS,ih,image]; cases image q r; simp [extend,forceEq]
def testS (d : Bool) (w ids : Nat) (q : Nat → V3) (i : Nat) := let (g,a,b) := Large.idAt ids i; Large.testID d w (g,a,b) && imageS q (MP.ar4 d g a b) == (1<<<i,0)
lemma testS_eq (d w ids q i) : testS d w ids q i = test d w ids q i := by simp [testS,test,imageS_eq]
end E8E7Sp1InstantonComplex.Replay.QuartNum.Ternary
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroDeleted
def S := Ternary.testS true 13619756937612 cert.1 (Ternary.func cert.2 1785 4093)
set_option maxRecDepth 8192 in
set_option trace.profiler true in
set_option trace.profiler.threshold 1 in
example : S 0 = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroDeleted
