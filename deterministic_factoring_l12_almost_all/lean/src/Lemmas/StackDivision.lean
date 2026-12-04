import Lemmas.StackDivisionDigit
namespace V7.Block.Division
set_option maxHeartbeats 1600000
/-- Canonical input/output convention: registers 0 and 1, all others blank. -/
abbrev inputs (n d : ℕ) := regs n.bits d.bits [] [] [] [] [] []
abbrev outputs := inputs
abbrev scan : Cmd 8 := .loop true 4 (digit false) (digit true)
abbrev prepare : Cmd 8 := .seq (move 1 7 2) (transfer 0 4)
abbrev flush : Cmd 8 := .seq (clear 7) (.seq (move 5 0 2) (move 6 1 2))
/-- Total division, with Nat's `(n / 0, n % 0) = (0,n)` convention. -/
def divmod : Cmd 8 := testEmpty 1 (move 0 1 2) (.seq prepare (.seq scan flush))
theorem scanRuns (d : ℕ) (hd : 0<d) (w : List Bool) (p : ℕ) : Runs scan (state w (p/d) (p%d) d) ((48*d.size+65)*w.length+1) (state [] ((Ripple.shift w p)/d) ((Ripple.shift w p)%d) d) := by
  let S := fun (bs : List Bool) (u : ℕ) => state bs (u/d) (u%d) d
  apply scanFold (α := ℕ) 4 (digit false) (digit true) S (fun u b => Nat.bit b u) (48*d.size+64) (by intros; rfl) _ w p
  intro b bs u
  have E : Function.update (S (b::bs) u) 4 bs = S bs u := by funext i; fin_cases i <;> rfl
  rw [E]; cases b <;> exact digitRuns _ _ _ _ hd
theorem prepareRuns (n d : ℕ) : Runs prepare (inputs n d) (4*d.size+2+2*n.size+1) (state n.bits.reverse 0 0 d) := by
  let A := regs n.bits [] [] [] [] [] [] d.bits
  have H := moveRuns (1 : Fin 8) 7 2 (by decide) (by decide) (by decide) (inputs n d) rfl rfl
  have E : wr (wr (inputs n d) 1 []) 7 d.bits = A := by funext i; fin_cases i <;> rfl
  change Runs _ _ (4*d.bits.length+2) (wr (wr (inputs n d) 1 []) 7 d.bits) at H
  rw [E,Nat.size_eq_bits_len] at H
  have J := transferRuns (0 : Fin 8) 4 (by decide) A
  change Runs _ _ (2*n.bits.length+1) (wr (wr A 4 (n.bits.reverse ++ [])) 0 []) at J
  have F : wr (wr A 4 n.bits.reverse) 0 [] = state n.bits.reverse 0 0 d := by funext i; fin_cases i <;> rfl
  rw [List.append_nil,F,Nat.size_eq_bits_len] at J
  exact (H.seq J).mono (by omega)
theorem flushRuns (q r d : ℕ) : Runs flush (state [] q r d) (2*d.size+4*q.size+4*r.size+5) (outputs q r) := by
  let A := regs [] [] [] [] [] q.bits r.bits []
  let B := regs q.bits [] [] [] [] [] r.bits []
  have H := clearRuns (7 : Fin 8) (state [] q r d)
  change Runs _ _ (2*d.bits.length+1) (wr (state [] q r d) 7 []) at H
  have E : wr (state [] q r d) 7 [] = A := by funext i; fin_cases i <;> rfl
  rw [E,Nat.size_eq_bits_len] at H
  have J := moveRuns (5 : Fin 8) 0 2 (by decide) (by decide) (by decide) A rfl rfl
  change Runs _ _ (4*q.bits.length+2) (wr (wr A 5 []) 0 q.bits) at J
  have F : wr (wr A 5 []) 0 q.bits = B := by funext i; fin_cases i <;> rfl
  rw [F,Nat.size_eq_bits_len] at J
  have K := moveRuns (6 : Fin 8) 1 2 (by decide) (by decide) (by decide) B rfl rfl
  change Runs _ _ (4*r.bits.length+2) (wr (wr B 6 []) 1 r.bits) at K
  have G : wr (wr B 6 []) 1 r.bits = outputs q r := by funext i; fin_cases i <;> rfl
  rw [G,Nat.size_eq_bits_len] at K
  exact (H.seq (J.seq K)).mono (by omega)
theorem divmodRuns (n d : ℕ) : Runs divmod (inputs n d) (64*(n.size+1)*(d.size+1)) (outputs (n/d) (n%d)) := by
  by_cases hd : d=0
  · subst d
    simp only [Nat.div_zero,Nat.mod_zero,Nat.size_zero,Nat.zero_add,Nat.mul_one]
    have H := moveRuns (0 : Fin 8) 1 2 (by decide) (by decide) (by decide) (inputs n 0) rfl rfl
    change Runs _ _ (4*n.bits.length+2) (wr (wr (inputs n 0) 0 []) 1 n.bits) at H
    have E : wr (wr (inputs n 0) 0 []) 1 n.bits = outputs 0 n := by funext i; fin_cases i <;> rfl
    rw [E,Nat.size_eq_bits_len] at H
    exact (Runs.branchNil (d := false) (i := (1 : Fin 8)) (z := .seq prepare (.seq scan flush)) (o := .seq prepare (.seq scan flush)) (show (inputs n 0) 1 = [] from rfl) H).mono (by omega)
  · have hp : 0<d := Nat.pos_of_ne_zero hd
    have hne : (inputs n d) 1 ≠ [] := by intro hh; change d.bits = [] at hh; have := Nat.size_pos.mpr hp; rw [←Nat.size_eq_bits_len,hh] at this; contradiction
    have G := scanRuns d hp n.bits.reverse 0
    have V : Ripple.shift n.bits.reverse 0 = n := by rw [Ripple.shift,List.foldl_reverse]; exact valueBits n
    rw [V,List.length_reverse,Nat.size_eq_bits_len,Nat.zero_div,Nat.zero_mod] at G
    have H := (prepareRuns n d).seq (G.seq (flushRuns (n/d) (n%d) d))
    have J := testEmptyRuns (1 : Fin 8) (move 0 1 2) (.seq prepare (.seq scan flush)) (inputs n d) (outputs (n/d) (n%d)) _ (by rw [ite_eq_right hne]; exact H)
    have sQ := Nat.size_le_size (Nat.div_le_self n d)
    have sR := Nat.size_le_size (Nat.mod_le n d)
    have m := Nat.le_mul_of_pos_right n.size (Nat.size_pos.mpr hp)
    exact J.mono (by nlinarith only [sQ,sR,m])
end V7.Block.Division
