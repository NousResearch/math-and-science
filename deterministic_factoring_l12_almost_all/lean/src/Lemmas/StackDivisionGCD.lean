import Lemmas.StackDivision
namespace V7.Block.Division
set_option maxHeartbeats 1600000
abbrev wide (x y b : List Bool) : Mem 9 := ![x,y,[],[],[],[],[],[],b]
abbrev pairMem (x y : ℕ) := wide x.bits y.bits []
abbrev inc8 (i : Fin 8) : Fin 9 := i.castLE (by decide)
def div9 : Cmd 9 := divmod.rename inc8
theorem div9Runs (n d : ℕ) (b : List Bool) : Runs div9 (wide n.bits d.bits b) (64*(n.size+1)*(d.size+1)) (wide (n/d).bits (n%d).bits b) := by
  obtain ⟨s,hs,h⟩ := divmodRuns n d
  let E := fun (m : Mem 8) => (![m 0,m 1,m 2,m 3,m 4,m 5,m 6,m 7,b] : Mem 9)
  exact ⟨s,hs,h.rename inc8 E (by intro m i; fin_cases i <;> rfl) (by intro m i a; funext j; fin_cases i <;> fin_cases j <;> rfl)⟩
abbrev euclidStep : Cmd 9 := .seq (clone 1 8 2) (.seq div9 (.seq (clear 0) (move 8 0 2)))
theorem euclidStepRuns (n d M : ℕ) (hn : n.size≤M) (hd : d.size≤M) : Runs euclidStep (pairMem n d) (80*(M+1)^2) (pairMem d (n%d)) := by
  have A := cloneRuns (1:Fin 9) 8 2 (by decide) (by decide) (by decide) (pairMem n d) rfl rfl
  have E : wr (pairMem n d) 8 d.bits = wide n.bits d.bits d.bits := by funext i; fin_cases i <;> rfl
  change Runs _ _ (5*d.bits.length+2) (wr (pairMem n d) 8 d.bits) at A
  rw [E,Nat.size_eq_bits_len] at A
  have B := div9Runs n d d.bits
  let Z := wide [] (n%d).bits d.bits
  have C := clearRuns (0:Fin 9) (wide (n/d).bits (n%d).bits d.bits)
  change Runs _ _ (2*(n/d).bits.length+1) (wr _ 0 []) at C
  have F : wr (wide (n/d).bits (n%d).bits d.bits) 0 [] = Z := by funext i; fin_cases i <;> rfl
  rw [F,Nat.size_eq_bits_len] at C
  have D := moveRuns (8:Fin 9) 0 2 (by decide) (by decide) (by decide) Z rfl rfl
  change Runs _ _ (4*d.bits.length+2) (wr (wr Z 8 []) 0 d.bits) at D
  have G : wr (wr Z 8 []) 0 d.bits = pairMem d (n%d) := by funext i; fin_cases i <;> rfl
  rw [G,Nat.size_eq_bits_len] at D
  have sq := (Nat.size_le_size (Nat.div_le_self n d)).trans hn
  have mx := Nat.mul_le_mul (Nat.succ_le_succ hn) (Nat.succ_le_succ hd)
  exact (A.seq (B.seq (C.seq D))).mono (by nlinarith only [mx,sq,hn,hd])
theorem halfSize {d r : ℕ} (hr : 0<r) (hlt : r<d) : (d%r).size < d.size := by
  have h : 2*(d%r) ≤ d := by
    have g := Nat.mod_lt d hr
    by_cases h : 2*r ≤ d
    · omega
    · rw [Nat.mod_eq_sub_mod hlt.le,Nat.mod_eq_of_lt (by omega : d-r<r)]; omega
  by_cases hz : d%r = 0
  · simp [hz,Nat.size_pos.mpr (by omega : 0<d)]
  · have hb : Nat.bit false (d%r) ≠ 0 := by simp [Nat.bit_val]; omega
    have s := Nat.size_bit hb
    have le : Nat.bit false (d%r) ≤ d := by simpa [Nat.bit_val] using h
    have := Nat.size_le_size le; omega
abbrev gcdbody : Cmd 9 := .seq euclidStep (testEmpty 1 .nop euclidStep)
def gcdBlock : Cmd 9 := .loop false 1 gcdbody gcdbody
private theorem word_nonempty {d : ℕ} (hd : 0<d) : d.bits ≠ [] := by intro hh; have := Nat.size_pos.mpr hd; rw [←Nat.size_eq_bits_len,hh] at this; contradiction
private theorem unfoldLoop {C : Cmd 9} {m n o : Mem 9} {s t : ℕ} (h : m 1 ≠ []) (p : Runs C m s n) (q : Runs (.loop false 1 C C) n t o) : Runs (.loop false 1 C C) m (s+t+1) o := by
  obtain ⟨a,bs,ha⟩ := List.exists_cons_of_ne_nil h
  obtain ⟨u,hu,eu⟩ := p; obtain ⟨v,hv,ev⟩ := q
  refine ⟨u+v+1,by omega,Exec.loopCons ha ?_ ev⟩
  cases a <;> exact eu
private theorem gcdShift (n d : ℕ) : Nat.gcd n d = Nat.gcd d (n%d) := by rw [Nat.gcd_comm n d,Nat.gcd_rec d n,Nat.gcd_comm (n%d) d]
theorem gcdBound (M t n d : ℕ) (hn : n.size≤M) (hd : d.size≤M) (ht : d.size≤t) : Runs gcdBlock (pairMem n d) ((160*(M+1)^2+3)*t+1) (pairMem (Nat.gcd n d) 0) := by
  induction t generalizing n d with
  | zero =>
    have he : d=0 := by by_contra h; have := Nat.size_pos.mpr (Nat.pos_of_ne_zero h); omega
    subst d; simpa only [gcdBlock,Nat.gcd_zero_right,Nat.mul_zero,Nat.zero_add] using Runs.exactRun (Exec.loopNil (d := false) (z := gcdbody) (o := gcdbody) (i := (1:Fin 9)) (show (pairMem n 0) 1 = [] from rfl))
  | succ t ih =>
    by_cases he : d=0
    · subst d; rw [Nat.gcd_zero_right]; exact (Runs.exactRun (Exec.loopNil (d := false) (z := gcdbody) (o := gcdbody) (i := (1:Fin 9)) (show (pairMem n 0) 1 = [] from rfl))).mono (by omega)
    · have hp := Nat.pos_of_ne_zero he
      have H := euclidStepRuns n d M hn hd
      have mr := Nat.mod_lt n hp
      have sr := (Nat.size_le_size mr.le).trans hd
      rw [gcdShift n d]
      by_cases hr : n%d = 0
      · rw [hr] at H; rw [hr,Nat.gcd_zero_right]
        have R := Runs.exactRun (Exec.nop (pairMem d 0))
        have T := testEmptyRuns (1:Fin 9) .nop euclidStep (pairMem d 0) (pairMem d 0) 1 (by exact R)
        have Z := Runs.exactRun (Exec.loopNil (d := false) (z := gcdbody) (o := gcdbody) (i := (1:Fin 9)) (show (pairMem d 0) 1 = [] from rfl))
        exact (unfoldLoop (C := gcdbody) (word_nonempty hp) (H.seq T) Z).mono (by nlinarith)
      · have pr := Nat.pos_of_ne_zero hr
        have J := euclidStepRuns d (n%d) M hd sr
        have T := testEmptyRuns (1:Fin 9) .nop euclidStep (pairMem d (n%d)) _ _ (by rw [ite_eq_right (show (pairMem d (n%d)) 1 ≠ [] from word_nonempty pr)]; exact J)
        have ss := halfSize pr mr
        have Z := ih (n%d) (d%(n%d)) sr (by omega) (by omega)
        rw [gcdShift d (n%d)]
        exact (unfoldLoop (C := gcdbody) (word_nonempty hp) (H.seq T) Z).mono (by rw [Nat.mul_succ]; omega)
theorem gcdRuns (n d : ℕ) : Runs gcdBlock (pairMem n d) (164*(n.size+d.size+1)^3) (pairMem (Nat.gcd n d) 0) := by
  let M := n.size+d.size
  have H := gcdBound M d.size n d (by dsimp [M]; omega) (by dsimp [M]; omega) le_rfl
  have le : d.size≤M+1 := by dsimp [M]; omega
  have G := Nat.mul_le_mul_left (160*(M+1)^2+3) le
  apply H.mono
  change (160*(M+1)^2+3)*d.size+1 ≤ 164*(M+1)^3
  nlinarith only [G]
end V7.Block.Division
