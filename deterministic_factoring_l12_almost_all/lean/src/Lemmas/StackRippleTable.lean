import Lemmas.StackBlockFrame
namespace V7.Block.Ripple
abbrev mem (x y r c : List Bool) : Mem 4 := ![x,y,r,c]
@[simp] theorem wr0 (x y r c w : List Bool) : wr (mem x y r c) 0 w = mem w y r c := by funext i; fin_cases i <;> rfl
@[simp] theorem wr1 (x y r c w : List Bool) : wr (mem x y r c) 1 w = mem x w r c := by funext i; fin_cases i <;> rfl
@[simp] theorem wr2 (x y r c w : List Bool) : wr (mem x y r c) 2 w = mem x y w c := by funext i; fin_cases i <;> rfl
@[simp] theorem wr3 (x y r c w : List Bool) : wr (mem x y r c) 3 w = mem x y r w := by funext i; fin_cases i <;> rfl
abbrev flag (b : Bool) : List Bool := if b then [true] else []
structure Digit where
  out : Bool
  carry : Bool
def addDigit (a b c : Bool) : Digit := ⟨(a.xor b).xor c, (a && b) || (a && c) || (b && c)⟩
def subDigit (a b c : Bool) : Digit := ⟨(a.xor b).xor c, ((!a) && b) || ((!a) && c) || (b && c)⟩
abbrev Table := Bool → Bool → Bool → Digit
def writeDigit (d : Digit) : Cmd 4 := .seq (.push 2 d.out) (if d.carry then .push 3 true else .nop)
def digit (T : Table) (a b : Bool) : Cmd 4 := .branch true 3 (writeDigit (T a b false)) (writeDigit (T a b true)) (writeDigit (T a b true))
def pair (T : Table) (a : Bool) : Cmd 4 := .branch true 1 (digit T a false) (digit T a false) (digit T a true)
def loopX (T : Table) : Cmd 4 := .loop true 0 (pair T false) (pair T true)
def loopY (T : Table) : Cmd 4 := .loop true 1 (digit T false false) (digit T false true)
theorem writeRuns (d : Digit) (x y r : List Bool) : Runs (writeDigit d) (mem x y r []) 2 (mem x y (d.out::r) (flag d.carry)) := by
  obtain ⟨v,b⟩ := d; unfold writeDigit
  have p := Runs.exactRun (Exec.push (mem x y r []) 2 v)
  change Runs _ _ 1 (wr (mem x y r []) 2 (v::r)) at p; rw [wr2] at p
  cases b
  · exact p.seq (Runs.exactRun (Exec.nop _))
  · have q := Runs.exactRun (Exec.push (mem x y (v::r) []) 3 true); change Runs _ _ 1 (wr _ 3 [true]) at q; rw [wr3] at q; exact p.seq q
theorem digitRuns (T : Table) (a b c : Bool) (x y r : List Bool) : Runs (digit T a b) (mem x y r (flag c)) 3 (mem x y ((T a b c).out::r) (flag (T a b c).carry)) := by
  cases c
  · exact Runs.branchNil (by rfl) (writeRuns _ _ _ _)
  · apply Runs.branchCons (v := true) (vs := []) (by rfl); change Runs _ (wr (mem x y r [true]) 3 []) _ _; rw [wr3]; exact writeRuns _ _ _ _
theorem pairRuns (T : Table) (a c : Bool) (x y r : List Bool) : Runs (pair T a) (mem x y r (flag c)) 4 (mem x y.tail ((T a (y.headD false) c).out::r) (flag (T a (y.headD false) c).carry)) := by
  cases y with
  | nil => exact Runs.branchNil (by rfl) (digitRuns _ _ _ _ _ _ _)
  | cons b bs => apply Runs.branchCons (v := b) (vs := bs) (by rfl); change Runs _ (wr (mem x (b::bs) r (flag c)) 1 bs) _ _; rw [wr1]; cases b <;> exact digitRuns _ _ _ _ _ _ _
abbrev Acc := List Bool × Bool
def tick (T : Table) (a b : Bool) (s : Acc) : Acc := let d := T a b s.2; (d.out::s.1,d.carry)
def passX (T : Table) : List Bool → List Bool → Acc → List Bool × Acc
 | [],y,s => (y,s)
 | a::xs,y,s => passX T xs y.tail (tick T a (y.headD false) s)
def passY (T : Table) : List Bool → Acc → Acc
 | [],s => s | b::bs,s => passY T bs (tick T false b s)
theorem loopXRuns (T : Table) (x y : List Bool) (s : Acc) : let p := passX T x y s; Runs (loopX T) (mem x y s.1 (flag s.2)) (5*x.length+1) (mem [] p.1 p.2.1 (flag p.2.2)) := by
  induction x generalizing y s with
  | nil => exact Runs.exactRun (.loopNil (by rfl))
  | cons a xs ih =>
    obtain ⟨j,hj,ej⟩ := pairRuns T a s.2 xs y s.1
    obtain ⟨u,hu,eu⟩ := ih y.tail (tick T a (y.headD false) s)
    have hb : Exec (pick a (pair T false) (pair T true)) (wr (mem (a::xs) y s.1 (flag s.2)) 0 xs) j (mem xs y.tail (tick T a (y.headD false) s).1 (flag (tick T a (y.headD false) s).2)) := by rw [wr0]; cases a <;> exact ej
    exact ⟨_,by simp only [List.length_cons]; omega,Exec.loopCons (by rfl) hb eu⟩
theorem loopYRuns (T : Table) (y : List Bool) (s : Acc) : let p := passY T y s; Runs (loopY T) (mem [] y s.1 (flag s.2)) (4*y.length+1) (mem [] [] p.1 (flag p.2)) := by
  induction y generalizing s with
  | nil => exact Runs.exactRun (.loopNil (by rfl))
  | cons b bs ih =>
    obtain ⟨j,hj,ej⟩ := digitRuns T false b s.2 [] bs s.1
    obtain ⟨u,hu,eu⟩ := ih (tick T false b s)
    have hb : Exec (pick b (digit T false false) (digit T false true)) (wr (mem [] (b::bs) s.1 (flag s.2)) 1 bs) j (mem [] bs (tick T false b s).1 (flag (tick T false b s).2)) := by rw [wr1]; cases b <;> exact ej
    exact ⟨_,by simp only [List.length_cons]; omega,Exec.loopCons (by rfl) hb eu⟩
def raw (T : Table) : Cmd 4 := .seq (loopX T) (loopY T)
def scan (T : Table) (x y : List Bool) (s : Acc) : Acc := let p := passX T x y s; passY T p.1 p.2
theorem passX_len (T : Table) (x y : List Bool) (s : Acc) : (passX T x y s).1.length ≤ y.length := by induction x generalizing y s with | nil => exact le_rfl | cons a xs ih => exact (ih ..).trans (by cases y <;> simp)
theorem rawRuns (T : Table) (x y : List Bool) (s : Acc) : let p := scan T x y s; Runs (raw T) (mem x y s.1 (flag s.2)) (5*x.length+4*y.length+2) (mem [] [] p.1 (flag p.2)) := by
  have h := (loopXRuns T x y s).seq (loopYRuns T (passX T x y s).1 (passX T x y s).2)
  have := passX_len T x y s
  exact h.mono (by omega)
end V7.Block.Ripple
