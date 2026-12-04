import Lemmas.SLUnaryConst
namespace V7.SLU
open Block
variable {k : ℕ}
abbrev bank (k : ℕ) : Fin 5 ↪ Fin (k+12) := (Fin.castAddEmb 7).trans (Fin.natAddEmb k)
abbrev single (i : Fin 5) (w : List Bool) : Mem 5 := wr (fun _ => []) i w
@[simp] theorem bankSep (d : Fin k) (i : Fin 5) : reg d ≠ bank k i := reg_ne_tmp d _
@[simp] theorem bankSep' (d : Fin k) (i : Fin 5) : bank k i ≠ reg d := (bankSep d i).symm
@[simp] theorem bankFree (i : Fin 5) : bank k i ≠ tmp k 11 := by intro h; have H := congrArg Fin.val h; change k+i.val = k+11 at H; omega
@[simp] theorem bankFree' (i : Fin 5) : tmp k 11 ≠ bank k i := (bankFree i).symm
@[simp] theorem bankEmpty (v : Val k) (i : Fin 5) : memory v (bank k i) = [] := getTmp ..
theorem mixSingle (v : Val k) (i : Fin 5) (w : List Bool) : mix (bank k) (memory v) (single i w) = wr (memory v) (bank k i) w := by
  have Z : mix (bank k) (memory v) (fun _ => []) = memory v := by
    funext j; by_cases h : ∃ t, bank k t = j
    · obtain ⟨t,rfl⟩ := h; rw [mix_get,bankEmpty]
    · simp only [mix,dite_eq_right h]
  rw [single,←mix_set,Z]
def liftCmd (d x : Fin k) (i j : Fin 5) (C : Cmd 5) : Cmd (k+12) :=
  (Division.clone (reg x) (bank k i) (tmp k 11)).seq ((C.rename (bank k)).seq ((clear (reg d)).seq (Division.move (bank k j) (reg d) (tmp k 11))))
theorem liftRuns (d x : Fin k) (i j : Fin 5) (C : Cmd 5) (v : Val k) (y B : ℕ) (h : Runs C (single i (v x).bits) B (single j y.bits)) : Runs (liftCmd d x i j C) (memory v) (5*(v x).size+B+2*(v d).size+4*y.size+5) (memory (Function.update v d y)) := by
  have A := Division.cloneRuns (reg x) (bank k i) (tmp k 11) (bankSep x i) (reg_ne_tmp x 11) (bankFree i) (memory v) (bankEmpty v i) (getTmp v 11)
  have R := h.embed (bank k) (memory v)
  rw [mixSingle,mixSingle] at R
  let n := wr (memory v) (bank k j) y.bits
  have D := clearRuns (reg d) n
  have getD : n (reg d) = (v d).bits := by rw [show n (reg d) = memory v (reg d) from Function.update_of_ne (bankSep d j) ..]; exact getReg v d
  have out := Division.moveRuns (bank k j) (reg d) (tmp k 11) (bankSep' d j) (bankFree j) (reg_ne_tmp d 11) (wr n (reg d) []) (by simp [wr]) (by simp only [n,wr,Function.update_of_ne (tmp_ne_reg 11 d),Function.update_of_ne (bankFree' j),getTmp])
  have getJ : wr n (reg d) [] (bank k j) = y.bits := by simp only [n,wr,Function.update_of_ne (bankSep' d j),Function.update_self]
  rw [getJ,Nat.size_eq_bits_len] at out
  rw [getD,Nat.size_eq_bits_len] at D
  simp only [getReg,Nat.size_eq_bits_len] at A
  have E : wr (wr (wr n (reg d) []) (bank k j) []) (reg d) y.bits = wr (memory v) (reg d) y.bits := by
    rw [show wr (wr n (reg d) []) (bank k j) [] = wr (wr n (bank k j) []) (reg d) [] from Function.update_comm (bankSep d j) ..]
    simp only [n,wr,Function.update_idem]; rw [←bankEmpty v j, Function.update_eq_self]
  rw [E,writeReg] at out
  exact (A.seq (R.seq (D.seq out))).mono (by omega)
end V7.SLU
