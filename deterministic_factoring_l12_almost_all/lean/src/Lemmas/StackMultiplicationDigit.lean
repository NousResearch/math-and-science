import Lemmas.StackMultiplicationCopy
import Lemmas.StackCountedLoop
namespace V7.Block.Mul
abbrev store (a d r c x s y : List Bool) : Mem 7 := Fin.append (Ripple.mem a d r c) (![x,s,y] : Mem 3)
@[simp] theorem wrA (a d r c x s y w : List Bool) : wr (store a d r c x s y) 0 w = store w d r c x s y := by funext i; fin_cases i <;> rfl
@[simp] theorem wrD (a d r c x s y w : List Bool) : wr (store a d r c x s y) 1 w = store a w r c x s y := by funext i; fin_cases i <;> rfl
@[simp] theorem wrS (a d r c x s y w : List Bool) : wr (store a d r c x s y) 5 w = store a d r c x w y := by funext i; fin_cases i <;> rfl
abbrev ready (a x : ℕ) (s y : List Bool) := store a.bits [] [] [] x.bits s y
def addCopy : Cmd 7 := (copy 4 1 2).seq (Ripple.add.rename (Fin.castAdd 3))
theorem addCopyRuns (a x : ℕ) (s y : List Bool) : Runs addCopy (ready a x s y) (8*a.size+12*x.size+7) (ready (a+x) x s y) := by
  have cp := copyRuns (4 : Fin 7) 1 2 (by decide) (by decide) (by decide) (ready a x s y) rfl
  change Runs _ _ (5*x.bits.length+2) (wr (store a.bits [] [] [] x.bits s y) 1 (x.bits++[])) at cp
  rw [wrD,List.append_nil,Nat.size_eq_bits_len] at cp
  have ad := (Ripple.addRuns a x).rightFrame (![x.bits,s,y] : Mem 3)
  exact (cp.seq ad).mono (by omega)
def digit (b : Bool) : Cmd 7 := if b then (consBit 0 false).seq addCopy else consBit 0 false
theorem digitRuns (b : Bool) (x p : ℕ) (s y : List Bool) : Runs (digit b) (ready (x*p) x s y) (8*(Nat.bit false (x*p)).size+12*x.size+9) (ready (x*Nat.bit b p) x s y) := by
  let a := x*p
  have d := consBitRuns 0 false a (ready a x s y) rfl
  change Runs _ _ 2 (wr (store a.bits [] [] [] x.bits s y) 0 _) at d; rw [wrA] at d
  cases b
  · have eq : x*Nat.bit false p = Nat.bit false a := by simp [Nat.bit_val,a]; ring
    rw [eq]; exact d.mono (by omega)
  · have eq : x*Nat.bit true p = Nat.bit false a + x := by simp [Nat.bit_val,a]; ring
    rw [eq]; exact (d.seq (addCopyRuns _ x s y)).mono (by dsimp [a]; omega)
end V7.Block.Mul
