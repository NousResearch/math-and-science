import Lemmas.SLUnaryLift
import Lemmas.StackBinarySuccessor
namespace V7.SLU
open Block
abbrev localStore (a : ℕ) (w : List Bool) : Mem 5 := Fin.append (Ripple.mem a.bits [] [] []) (fun _ : Fin 1 => w)
abbrev lenStep : Cmd 5 := Ripple.succCmd.rename (Fin.castAdd 1)
abbrev lenCore : Cmd 5 := .loop true 4 lenStep lenStep
@[simp] theorem local4 (a : ℕ) (w : List Bool) : localStore a w 4 = w := by change Fin.append _ _ (Fin.natAdd 4 (0 : Fin 1)) = _; exact Fin.append_right ..
theorem popLocal (a : ℕ) (w z : List Bool) : wr (localStore a w) 4 z = localStore a z := by funext i; fin_cases i <;> rfl
theorem lenCoreAux (w : List Bool) (a T : ℕ) (hT : a+w.length ≤ T) : Runs lenCore (localStore a w) ((8*T.size+14)*w.length+1) (localStore (a+w.length) []) := by
  induction w generalizing a with
  | nil => simpa using Runs.exactRun (Exec.loopNil (i:=4) (m:=localStore a []) (z:=lenStep) (o:=lenStep) (d:=true) (local4 a []))
  | cons b w ih =>
    have hb := (Ripple.succRuns a).rightFrame (fun _ : Fin 1 => w)
    change Runs lenStep (localStore a w) _ (localStore (a+1) w) at hb
    obtain ⟨s,hs,es⟩ := hb
    obtain ⟨t,ht,et⟩ := ih (a+1) (by simp at hT; omega)
    have H : Exec (pick b lenStep lenStep) (readTail true (localStore a (b::w)) 4 w) s (localStore (a+1) w) := by simpa [readTail,popLocal,pick] using es
    have E := Exec.loopCons (local4 a (b::w)) H et
    have ha : a.size ≤ T.size := Nat.size_le_size (by simp at hT; omega)
    refine ⟨s+t+1,?_,?_⟩
    · simp only [List.length_cons,Nat.mul_add,Nat.mul_one]; omega
    · simpa [lenCore,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using E
theorem lenCoreRuns (x : ℕ) : Runs lenCore (single 4 x.bits) ((8*x.size.size+14)*x.size+1) (single 0 x.size.bits) := by
  have h := lenCoreAux x.bits 0 x.size (by simp [Nat.size_eq_bits_len]); simp only [Nat.size_eq_bits_len,Nat.zero_add] at h
  have I : localStore 0 x.bits = single 4 x.bits := by funext i; fin_cases i <;> rfl
  have O : localStore x.size [] = single 0 x.size.bits := by funext i; fin_cases i <;> rfl
  rwa [I,O] at h
def setLength {k} (d x : Fin k) : Cmd (k+12) := liftCmd d x 4 0 lenCore
theorem lengthRuns {k} (d x : Fin k) (v : Val k) : Runs (setLength d x) (memory v) (20*((v x).size+(v d).size+2)^2) (memory (Function.update v d (v x).size)) := by
  have h := liftRuns d x 4 0 lenCore v (v x).size _ (lenCoreRuns _)
  have t : (v x).size.size ≤ (v x).size := Nat.size_le.mpr Nat.lt_two_pow_self
  have p := Nat.mul_le_mul_right (v x).size t
  exact h.mono (by nlinarith [Nat.zero_le ((v x).size*(v d).size)])
end V7.SLU
