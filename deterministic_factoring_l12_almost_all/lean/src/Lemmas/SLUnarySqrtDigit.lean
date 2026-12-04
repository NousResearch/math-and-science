import Lemmas.StackMultiplicationDigit
import Lemmas.StackDivisionWords
import Mathlib.Data.Nat.Sqrt
namespace V7.SLU.Sqrt
open Block
open Block.Mul (store wrA wrD wrS)
abbrev ready (r q : ℕ) (w : List Bool) := store r.bits [] [] [] q.bits [] w
abbrev pair (h l : Bool) (r : ℕ) := Nat.bit l (Nat.bit h r)
abbrev trial (q : ℕ) := Nat.bit true (Nat.bit false q)
theorem pairEq (h l : Bool) (r : ℕ) : pair h l r = 4*r+(2*h.toNat+l.toNat) := by simp [pair,Nat.bit_val]; ring
theorem trialEq (q : ℕ) : trial q = 4*q+1 := by simp [trial,Nat.bit_val]; ring
@[simp] theorem wrF (a b c d e f g z : List Bool) : wr (store a b c d e f g) 3 z = store a b c z e f g := by funext i; fin_cases i <;> rfl
@[simp] theorem wrQ (a b c d e f g z : List Bool) : wr (store a b c d e f g) 4 z = store a b c d z f g := by funext i; fin_cases i <;> rfl
@[simp] theorem wrW (a b c d e f g z : List Bool) : wr (store a b c d e f g) 6 z = store a b c d e f z := by funext i; fin_cases i <;> rfl
abbrev pairCmd (i : Fin 7) (h l : Bool) : Cmd 7 := (consBit i h).seq (consBit i l)
theorem pairRuns (i : Fin 7) (h l : Bool) (n : ℕ) (m : Mem 7) (hm : m i = n.bits) : Runs (pairCmd i h l) m 4 (wr m i (pair h l n).bits) := by
  have A := consBitRuns i h n m hm
  have B := consBitRuns i l (Nat.bit h n) (wr m i (Nat.bit h n).bits) (by simp [wr]); simpa only [wr,Function.update_idem] using A.seq B
abbrev form (h l : Bool) : Cmd 7 := (pairCmd 0 h l).seq ((Division.clone 4 1 2).seq ((pairCmd 1 false true).seq (Division.clone 0 5 2)))
theorem formRuns (h l : Bool) (r q : ℕ) (w : List Bool) : Runs (form h l) (ready r q w) (5*q.size+5*(pair h l r).size+12) (store (pair h l r).bits (trial q).bits [] [] q.bits (pair h l r).bits w) := by
  let R := pair h l r
  have A := pairRuns 0 h l r (ready r q w) rfl
  change Runs _ _ 4 (wr (store _ _ _ _ _ _ _) 0 R.bits) at A; rw [wrA] at A
  have B := Division.cloneRuns (4 : Fin 7) 1 2 (by decide) (by decide) (by decide) (store R.bits [] [] [] q.bits [] w) rfl rfl
  change Runs _ _ (5*q.bits.length+2) (wr (store _ _ _ _ _ _ _) 1 q.bits) at B; rw [Nat.size_eq_bits_len,wrD] at B
  have C := pairRuns 1 false true q (store R.bits q.bits [] [] q.bits [] w) rfl
  change Runs _ _ 4 (wr (store _ _ _ _ _ _ _) 1 (trial q).bits) at C; rw [wrD] at C
  have D := Division.cloneRuns (0 : Fin 7) 5 2 (by decide) (by decide) (by decide) (store R.bits (trial q).bits [] [] q.bits [] w) rfl rfl
  change Runs _ _ (5*R.bits.length+2) (wr (store _ _ _ _ _ _ _) 5 R.bits) at D; rw [Nat.size_eq_bits_len,wrS] at D
  exact (A.seq (B.seq (C.seq D))).mono (by dsimp [R];omega)
abbrev restore : Cmd 7 := (Division.move 5 0 2).seq (consBit 4 false)
abbrev keep : Cmd 7 := (clear 5).seq (consBit 4 true)
abbrev choose : Cmd 7 := .branch true 3 keep restore restore
abbrev qr (R q : ℕ) := if R<trial q then (R,Nat.bit false q) else (R-trial q,Nat.bit true q)
theorem chooseRuns (R q : ℕ) (w : List Bool) : Runs choose (store (R-trial q).bits [] [] (Ripple.flag (decide (R<trial q))) q.bits R.bits w) (4*R.size+5) (ready (qr R q).1 (qr R q).2 w) := by
  by_cases e : R<trial q
  · simp only [decide_eq_true e,Nat.sub_eq_zero_of_le e.le,qr,ite_eq_left e]
    apply Runs.branchCons (v:=true) (vs:=[]) (by rfl)
    have A := Division.moveRuns (5 : Fin 7) 0 2 (by decide) (by decide) (by decide) (store [] [] [] [] q.bits R.bits w) rfl rfl
    change Runs _ _ (4*R.bits.length+2) (wr (wr (store _ _ _ _ _ _ _) 5 []) 0 R.bits) at A; rw [wrS,wrA,Nat.size_eq_bits_len] at A
    have B := consBitRuns 4 false q (store R.bits [] [] [] q.bits [] w) rfl
    change Runs _ _ _ (wr (store _ _ _ _ _ _ _) 4 _) at B; rw [wrQ] at B
    change Runs restore (wr (store _ _ _ _ _ _ _) 3 []) _ _; rw [wrF]
    exact (A.seq B).mono (by omega)
  · simp only [decide_eq_false e,qr,ite_eq_right e]
    apply Runs.branchNil (by rfl)
    have A := clearRuns (5 : Fin 7) (store (R-trial q).bits [] [] [] q.bits R.bits w)
    change Runs _ _ (2*R.bits.length+1) (wr (store _ _ _ _ _ _ _) 5 []) at A; rw [wrS,Nat.size_eq_bits_len] at A
    have B := consBitRuns 4 true q (store (R-trial q).bits [] [] [] q.bits [] w) rfl
    change Runs _ _ _ (wr (store _ _ _ _ _ _ _) 4 _) at B; rw [wrQ] at B
    exact (A.seq B).mono (by omega)
def digit (h l : Bool) : Cmd 7 := (form h l).seq ((Ripple.sub.rename (Fin.castAdd 3)).seq choose)
theorem digitRuns (h l : Bool) (r q : ℕ) (w : List Bool) : Runs (digit h l) (ready r q w) (17*(pair h l r).size+7*(trial q).size+5*q.size+21) (ready (qr (pair h l r) q).1 (qr (pair h l r) q).2 w) := by
  let R := pair h l r
  have A := formRuns h l r q w
  have B := (Ripple.subRuns R (trial q)).rightFrame (![q.bits,R.bits,w] : Mem 3)
  exact (A.seq (B.seq (chooseRuns R q w))).mono (by dsimp [R]; omega)
end V7.SLU.Sqrt
