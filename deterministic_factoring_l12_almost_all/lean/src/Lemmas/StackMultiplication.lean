import Lemmas.StackMultiplicationDigit
namespace V7.Block.Mul
/-- Copy the multiplier then reverse that copy so the destructive scan sees its MSB first. -/
def prepare : Cmd 7 := (copy 6 1 2).seq (transfer 1 5)
theorem prepareRuns (x y : ℕ) : Runs prepare (ready 0 x [] y.bits) (7*y.size+3) (ready 0 x y.bits.reverse y.bits) := by
  have cp := copyRuns (6 : Fin 7) 1 2 (by decide) (by decide) (by decide) (ready 0 x [] y.bits) rfl
  change Runs _ _ (5*y.bits.length+2) (wr (store [] [] [] [] x.bits [] y.bits) 1 (y.bits++[])) at cp
  rw [wrD,List.append_nil,Nat.size_eq_bits_len] at cp
  have tr := transferRuns (1 : Fin 7) 5 (by decide) (store [] y.bits [] [] x.bits [] y.bits)
  change Runs _ _ (2*y.bits.length+1) (wr (wr (store [] y.bits [] [] x.bits [] y.bits) 5 (y.bits.reverse++[])) 1 []) at tr
  rw [List.append_nil,wrS,wrD,Nat.size_eq_bits_len] at tr
  exact (cp.seq tr).mono (by omega)
private theorem sizeProd (x p : ℕ) : (x*p).size ≤ x.size+p.size := by
  apply Nat.size_le.mpr; rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_le (Nat.size_le.mp (le_refl _)) (Nat.le_of_lt (Nat.size_le.mp (le_refl _))) (by positivity)
private theorem sizeBit (b : Bool) (x : ℕ) : (Nat.bit b x).size ≤ x.size+1 := by
  by_cases h : Nat.bit b x = 0
  · simp [h]
  · rw [Nat.size_bit h]
def scan : Cmd 7 := .loop true 5 (digit false) (digit true)
/-- The used prefix and remaining work bits share one size budget, so each addition is linear in total input width. -/
theorem scanRuns (x L : ℕ) (y w : List Bool) (p : ℕ) (budget : p.size+w.length ≤ L) : Runs scan (ready (x*p) x w y) ((20*x.size+8*L+18)*w.length+1) (ready (x*(w.foldl (fun u b => Nat.bit b u) p)) x [] y) := by
  induction w generalizing p with
  | nil => exact Runs.exactRun (Exec.loopNil (by rfl))
  | cons b w ih =>
    have hp := sizeBit b p
    have hb : (Nat.bit b p).size+w.length ≤ L := by simp only [List.length_cons] at budget; omega
    obtain ⟨s,hs,es⟩ := digitRuns b x p w y
    obtain ⟨t,ht,et⟩ := ih (Nat.bit b p) hb
    have e : Exec (pick b (digit false) (digit true)) (readTail true (ready (x*p) x (b::w) y) 5 w) s (ready (x*Nat.bit b p) x w y) := by
      change Exec _ (wr (store (x*p).bits [] [] [] x.bits (b::w) y) 5 w) _ _; rw [wrS]; cases b <;> exact es
    have G := Exec.loopCons (show ready (x*p) x (b::w) y (5 : Fin 7) = b::w from rfl) e et
    refine ⟨_,?_,G⟩
    have h1 := sizeProd x p; have h2 := sizeBit false (x*p)
    simp only [List.length_cons,Nat.mul_succ] at budget ⊢; omega
/-- Seven-register binary multiplier. The first four cells belong to ripple addition, so neither persistent input is aliased by an addition. -/
def mul : Cmd 7 := prepare.seq scan
theorem mulRuns (x y : ℕ) : Runs mul (store [] [] [] [] x.bits [] y.bits) (32*(x.size+y.size+1)^2) (store (x*y).bits [] [] [] x.bits [] y.bits) := by
  have h := scanRuns x y.size y.bits y.bits.reverse 0 (by simp [Nat.size_eq_bits_len])
  have he : y.bits.reverse.foldl (fun u b => Nat.bit b u) 0 = y := by rw [List.foldl_reverse]; exact valueBits y
  rw [he,Nat.mul_zero,List.length_reverse,Nat.size_eq_bits_len] at h
  exact ((prepareRuns x y).seq h).mono (by nlinarith [Nat.zero_le (x.size*y.size)])
end V7.Block.Mul
