import Lemmas.SLUnaryConst
namespace V7.SLU
open Block
variable {k : ℕ}
def setCopy (d x : Fin k) : Cmd (k+12) := if x=d then .nop else (clear (reg d)).seq (Division.clone (reg x) (reg d) (tmp k 0))
theorem copyRuns (d x : Fin k) (v : Val k) : Runs (setCopy d x) (memory v) (2*(v d).size+5*(v x).size+3) (memory (Function.update v d (v x))) := by
  by_cases eq : x=d
  · subst x; simp [setCopy,Function.update_eq_self]; exact (Runs.exactRun (Exec.nop _)).mono (by omega)
  · have ne := (Fin.castAdd_injective k 12).ne eq
    have H := (clearRuns (reg d) (memory v)).seq (Division.cloneRuns (reg x) (reg d) (tmp k 0) ne (reg_ne_tmp x 0) (reg_ne_tmp d 0) _ (by simp [wr]) (by simp only [wr,Function.update_of_ne (tmp_ne_reg 0 d),getTmp]))
    simp only [getReg,wr,Function.update_of_ne ne,Function.update_idem,Nat.size_eq_bits_len,writeReg] at H
    simpa [setCopy,eq] using H.mono (show 2*(v d).size+1+(5*(v x).size+2) ≤ 2*(v d).size+5*(v x).size+3 by omega)
end V7.SLU
