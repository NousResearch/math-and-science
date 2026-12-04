import Lemmas.StackDivisionWords
import Lemmas.ArithmeticMacros
namespace V7.Block.Division
set_option maxHeartbeats 1600000
abbrev regs (x y t f w q r d : List Bool) : Mem 8 := ![x,y,t,f,w,q,r,d]
abbrev state (w : List Bool) (q r d : ℕ) := regs [] [] [] [] w q.bits r.bits d.bits
private theorem up0 (x y t f w q r d a) : wr (regs x y t f w q r d) 0 a = regs a y t f w q r d := by funext i; fin_cases i <;> rfl
private theorem up1 (x y t f w q r d a) : wr (regs x y t f w q r d) 1 a = regs x a t f w q r d := by funext i; fin_cases i <;> rfl
private theorem up3 (x y t f w q r d a) : wr (regs x y t f w q r d) 3 a = regs x y t a w q r d := by funext i; fin_cases i <;> rfl
private theorem up5 (x y t f w q r d a) : wr (regs x y t f w q r d) 5 a = regs x y t f w a r d := by funext i; fin_cases i <;> rfl
private theorem up6 (x y t f w q r d a) : wr (regs x y t f w q r d) 6 a = regs x y t f w q a d := by funext i; fin_cases i <;> rfl
abbrev port (i : Fin 4) : Fin 8 := i.castLE (by decide)
def sub : Cmd 8 := Ripple.sub.rename port
theorem sub8 (x y : ℕ) (w q r d : List Bool) : Runs sub (regs x.bits y.bits [] [] w q r d) (8*x.size+7*y.size+4) (regs (x-y).bits [] [] (Ripple.flag (decide (x<y))) w q r d) := by
  obtain ⟨s,hs,h⟩ := Ripple.subRuns x y
  let E := fun (m : Mem 4) => regs (m 0) (m 1) (m 2) (m 3) w q r d
  exact ⟨s,hs,h.rename port E (by intro m i; fin_cases i <;> rfl) (by intro m i a; funext j; fin_cases i <;> fin_cases j <;> rfl)⟩
abbrev finish : Cmd 8 := .branch true 3 (.seq (clear 6) (.seq (move 0 6 2) (consBit 5 true))) (consBit 5 false) (consBit 5 false)
theorem finishRuns (w : List Bool) (q z d : ℕ) : Runs finish (regs (z-d).bits [] [] (Ripple.flag (decide (z<d))) w q.bits z.bits d.bits) (6*z.size+8) (state w (Nat.bit (decide (d≤z)) q) (if d≤z then z-d else z) d) := by
  by_cases hz : d ≤ z
  · have hn := not_lt_of_ge hz
    simp only [decide_eq_false hn,decide_eq_true hz,ite_eq_left hz]
    let A := regs (z-d).bits [] [] [] w q.bits z.bits d.bits
    let B := regs (z-d).bits [] [] [] w q.bits [] d.bits
    let C := regs [] [] [] [] w q.bits (z-d).bits d.bits
    have H := clearRuns (6 : Fin 8) A
    change Runs _ A (2*z.bits.length+1) (wr A 6 []) at H
    have H' : Runs (clear 6) A (2*z.size+1) B := by simpa only [A,B,up6,Nat.size_eq_bits_len] using H
    have J := moveRuns (0 : Fin 8) 6 2 (by decide) (by decide) (by decide) B rfl rfl
    change Runs _ B (4*(z-d).bits.length+2) (wr (wr B 0 []) 6 (z-d).bits) at J
    have J' : Runs (move 0 6 2) B (4*(z-d).size+2) C := by simpa only [B,C,up0,up6,Nat.size_eq_bits_len] using J
    have L := consBitRuns 5 true q C rfl
    rw [show wr C 5 (Nat.bit true q).bits = state w (Nat.bit true q) (z-d) d from up5 ..] at L
    have G := Runs.branchNil (d := true) (i := (3 : Fin 8)) (z := consBit 5 false) (o := consBit 5 false) (show A 3 = [] from rfl) (H'.seq (J'.seq L))
    have sz := Nat.size_le_size (Nat.sub_le z d)
    exact G.mono (by omega)
  · simp only [decide_eq_true (show z<d by omega),decide_eq_false hz,ite_eq_right hz,Nat.sub_eq_zero_of_le (by omega : z≤d)]
    let A := regs [] [] [] [true] w q.bits z.bits d.bits
    have J := consBitRuns (5 : Fin 8) false q (state w q z d) rfl
    rw [show wr (state w q z d) 5 (Nat.bit false q).bits = state w (Nat.bit false q) z d from up5 ..] at J
    have T : readTail true A 3 [] = state w q z d := up3 ..
    apply Runs.mono (b := 6*z.size+8) (a := 2+1) _ (by omega)
    apply Runs.branchCons (v := true) (vs := []) (show A 3 = [true] from rfl)
    rw [T]; exact J
abbrev digit (b : Bool) : Cmd 8 := .seq (consBit 6 b) (.seq (clone 6 0 2) (.seq (clone 7 1 2) (.seq sub finish)))
theorem digitRuns (b : Bool) (w : List Bool) (p d : ℕ) (hd : 0 < d) : Runs (digit b) (state w (p/d) (p%d) d) (48*d.size+64) (state w ((Nat.bit b p)/d) ((Nat.bit b p)%d) d) := by
  let q := p/d
  let r := p%d
  let z := Nat.bit b r
  let Q := Nat.bit (decide (d≤z)) q
  let R := if d≤z then z-d else z
  have HR : r < d := Nat.mod_lt p hd
  have PQ : q*d+r = p := by simpa only [q,r,Nat.mul_comm] using Nat.div_add_mod p d
  have HE := V7.restoringDigit d q r b.toNat hd HR (by cases b <;> decide)
  have HQ : Nat.bit b p = Q*d+R ∧ R<d := by
    change (2*(q*d+r)+b.toNat = (2*q+(if d≤2*r+b.toNat then 1 else 0))*d+(if d≤2*r+b.toNat then 2*r+b.toNat-d else 2*r+b.toNat)) ∧ _ at HE
    by_cases hz : d≤2*r+b.toNat <;> simpa [Q,R,z,Nat.bit_val,PQ,hz] using HE
  have eqQ : (Nat.bit b p)/d = Q := by rw [HQ.1,Nat.mul_comm Q d,Nat.mul_add_div hd,Nat.div_eq_of_lt HQ.2,Nat.add_zero]
  have eqR : (Nat.bit b p)%d = R := by rw [HQ.1,Nat.mul_comm Q d,Nat.mul_add_mod,Nat.mod_eq_of_lt HQ.2]
  rw [eqQ,eqR]
  let A := state w q r d
  let B := state w q z d
  let C := regs z.bits [] [] [] w q.bits z.bits d.bits
  let D := regs z.bits d.bits [] [] w q.bits z.bits d.bits
  have H := consBitRuns (6 : Fin 8) b r A rfl
  have H' : Runs (consBit 6 b) A 2 B := by simpa only [A,B,state,z,up6] using H
  have I := cloneRuns (6 : Fin 8) 0 2 (by decide) (by decide) (by decide) B rfl rfl
  change Runs _ B (5*z.bits.length+2) (wr B 0 z.bits) at I
  have I' : Runs (clone 6 0 2) B (5*z.size+2) C := by simpa only [B,C,state,up0,Nat.size_eq_bits_len] using I
  have J := cloneRuns (7 : Fin 8) 1 2 (by decide) (by decide) (by decide) C rfl rfl
  change Runs _ C (5*d.bits.length+2) (wr C 1 d.bits) at J
  have J' : Runs (clone 7 1 2) C (5*d.size+2) D := by simpa only [C,D,up1,Nat.size_eq_bits_len] using J
  have G := H'.seq (I'.seq (J'.seq ((sub8 z d w q.bits z.bits d.bits).seq (finishRuns w q z d))))
  have sz : z.size ≤ d.size+1 := by
    by_cases h : z=0
    · simp [h]
    · exact (Nat.size_bit h).le.trans (Nat.succ_le_succ (Nat.size_le_size HR.le))
  exact G.mono (by omega)
end V7.Block.Division
