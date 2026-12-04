import Lemmas.StackDivisionWords
namespace V7.SLU
open Block
variable {k : ℕ}
abbrev Val (k : ℕ) := Fin k → ℕ
abbrev memory (v : Val k) : Mem (k+12) := Fin.append (fun i => (v i).bits) (fun _ => [])
abbrev reg (i : Fin k) := Fin.castAdd 12 i
abbrev tmp (k : ℕ) (i : Fin 12) := Fin.natAdd k i
@[simp] theorem getReg (v : Val k) (i : Fin k) : memory v (reg i) = (v i).bits := Fin.append_left ..
@[simp] theorem getTmp (v : Val k) (i : Fin 12) : memory v (tmp k i) = [] := Fin.append_right ..
@[simp] theorem reg_ne_tmp (i : Fin k) (t : Fin 12) : reg i ≠ tmp k t := by intro h; have := congrArg Fin.val h; simp [reg,tmp] at this; omega
@[simp] theorem tmp_ne_reg (t : Fin 12) (i : Fin k) : tmp k t ≠ reg i := (reg_ne_tmp i t).symm
@[simp] theorem writeReg (v : Val k) (d : Fin k) (y : ℕ) : wr (memory v) (reg d) y.bits = memory (Function.update v d y) := by
  funext j; refine Fin.addCases (fun t => ?_) (fun t => ?_) j
  · change wr (memory v) (reg d) y.bits (reg t) = memory _ (reg t)
    by_cases h : t=d
    · subst t; simp [wr]
    · have h' := (Fin.castAdd_injective k 12).ne h
      simp [wr,Function.update_of_ne h',Function.update_of_ne h,reg] at *
  · change wr (memory v) (reg d) y.bits (tmp k t) = memory _ (tmp k t)
    simp [wr,Function.update_of_ne]
def literal (i : Fin k) : List Bool → Cmd k
  | [] => .nop
  | b::w => (literal i w).seq (.push i b)
theorem literalRuns (i : Fin k) (w : List Bool) (m : Mem k) : Runs (literal i w) m (w.length+1) (wr m i (w++m i)) := by
  induction w with
  | nil => simpa [literal,wr,Function.update_eq_self] using Runs.exactRun (Exec.nop m)
  | cons b w ih => simpa [literal,wr,Function.update_idem] using ih.seq (Runs.exactRun (Exec.push _ i b))
def setConst (d : Fin k) (c : ℕ) : Cmd (k+12) := (clear (reg d)).seq (literal (reg d) c.bits)
theorem constRuns (d : Fin k) (c : ℕ) (v : Val k) : Runs (setConst d c) (memory v) (2*(v d).size+c.size+2) (memory (Function.update v d c)) := by
  have h := (clearRuns (reg d) (memory v)).seq (literalRuns (reg d) c.bits _)
  simp [wr,Function.update_idem,Nat.size_eq_bits_len] at h
  exact h.mono (by omega)
end V7.SLU
