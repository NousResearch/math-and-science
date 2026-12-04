import Lemmas.SLUnaryLift
import Lemmas.StackBinarySuccessor
namespace V7.SLU
open Block
abbrev powStore (n a : ℕ) : Mem 5 := Count.frame n (fun _ : Fin 1 => (2^a).bits)
def powCore : Cmd 5 := (.push 4 true : Cmd 5).seq (Count.loop (k:=1) (.push 4 false))
theorem bitsPow (a : ℕ) : (2^(a+1)).bits = false::(2^a).bits := by rw [Nat.pow_succ']; exact Nat.bits_append_bit (2^a) false (by simp)
theorem powPush (n a : ℕ) : Runs (.push 4 false) (powStore n a) 1 (powStore n (a+1)) := by
  have h := Runs.exactRun (Exec.push (powStore n a) 4 false)
  convert h using 1
  funext i; fin_cases i <;> first | rfl | exact bitsPow _
theorem foldSucc (l : List ℕ) (a : ℕ) : l.foldl (fun u _ => u+1) a = a+l.length := by induction l generalizing a with | nil => simp | cons x l ih => simp [ih,Nat.add_comm,Nat.add_left_comm]
theorem countdownRuns (n : ℕ) : Runs (Count.loop (k:=1) (.push 4 false)) (powStore n 0) (n*(1+8*n.size+13)+1) (powStore 0 n) := by
  have h := Count.loopRuns (k:=1) (α:=ℕ) (.push 4 false) (fun a _ => (2^a).bits) (fun _ a => a+1) n 1 (fun i _ a => powPush (i+1) a) n le_rfl 0
  simpa [powStore,foldSucc] using h
theorem powCoreRuns (n : ℕ) : Runs powCore (single 0 n.bits) (1+(n*(1+8*n.size+13)+1)) (single 4 (2^n).bits) := by
  have h := Runs.exactRun (Exec.push (single 0 n.bits) 4 true)
  have I : Function.update (single 0 n.bits) 4 (true::single 0 n.bits 4) = powStore n 0 := by funext i; fin_cases i <;> rfl
  have O : powStore 0 n = single 4 (2^n).bits := by funext i; fin_cases i <;> rfl
  rw [I] at h; rw [←O]; exact h.seq (countdownRuns n)
def setPow {k} (d x : Fin k) : Cmd (k+12) := liftCmd d x 0 4 powCore
theorem powRuns {k} (d x : Fin k) (v : Val k) : Runs (setPow d x) (memory v) (20*((v d).size+(v x).size+(2^(v x)).size+2)^2) (memory (Function.update v d (2^(v x)))) := by
  have h := liftRuns d x 0 4 powCore v (2^(v x)) _ (powCoreRuns _)
  apply h.mono; rw [Nat.size_pow]; nlinarith [Nat.zero_le ((v x).size*(v d).size),Nat.zero_le ((v x)*(v d).size)]
end V7.SLU
