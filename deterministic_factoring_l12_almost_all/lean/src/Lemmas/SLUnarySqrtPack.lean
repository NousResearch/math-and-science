import Lemmas.StackMultiplicationDigit
import Mathlib.Data.Nat.Sqrt
namespace V7.SLU.Sqrt
open Block
def pairs : List Bool → List (Bool × Bool)
  | [] => []
  | [l] => [(false,l)]
  | l::h::w => (h,l)::pairs w
def stream (s : List (Bool × Bool)) : List Bool := s.flatMap fun p => [p.1,p.2]
def packed (w : List Bool) := stream (pairs w).reverse
theorem pairsLen (w : List Bool) : (pairs w).length ≤ w.length := by
  induction w using pairs.induct with
  | case1 => decide
  | case2 l => simp [pairs]
  | case3 l h w ih => simp [pairs];omega
abbrev mini (p : Bool × Bool) (u : ℕ) := Nat.bit p.2 (Nat.bit p.1 u)
theorem decode (w : List Bool) : (pairs w).foldr mini 0 = value w := by
  induction w using pairs.induct with
  | case1 => rfl
  | case2 l => rfl
  | case3 l h w ih => simp only [pairs,List.foldr_cons,ih]
abbrev blank (a b : List Bool) : Mem 7 := Block.Mul.store a [] [] [] [] [] b
abbrev afterLow (l : Bool) : Cmd 7 := (.push 6 l : Cmd 7).seq (.branch true 0 (.push 6 false) (.push 6 false) (.push 6 true))
def prepare : Cmd 7 := .loop true 0 (afterLow false) (afterLow true)
theorem wrBlank0 (a b z : List Bool) : wr (blank a b) 0 z = blank z b := Block.Mul.wrA ..
theorem wrBlank6 (a b z : List Bool) : wr (blank a b) 6 z = blank a z := by funext i;fin_cases i <;> rfl
theorem pushB (a b : List Bool) (j : Bool) : Runs (.push 6 j) (blank a b) 1 (blank a (j::b)) := by
  have h := Runs.exactRun (Exec.push (blank a b) 6 j);change Runs _ _ _ (wr (blank a b) 6 (j::b)) at h; rwa [wrBlank6] at h
theorem tailB (l h : Bool) (w a : List Bool) : Runs (afterLow l) (blank (h::w) a) 3 (blank w (h::l::a)) := by
  change Runs ((.push 6 l : Cmd 7).seq (.branch true 0 (.push 6 false) (.push 6 false) (.push 6 true))) (blank (h::w) a) (1 + 2) (blank w (h::l::a))
  exact (pushB (h::w) a l).seq (Runs.branchCons (v:=h) (vs:=w) (by rfl) (by
    change Runs _ (wr (blank (h::w) (l::a)) 0 w) _ _; rw [wrBlank0]; cases h <;> exact pushB ..))
theorem tailSingle (l : Bool) (a : List Bool) : Runs (afterLow l) (blank [] a) 3 (blank [] (false::l::a)) := by
  exact (pushB [] a l).seq (Runs.branchNil (by rfl) (pushB [] (l::a) false))
theorem packRuns (w a : List Bool) : Runs prepare (blank w a) (5*w.length+1) (blank [] (packed w++a)) := by
  induction w using pairs.induct generalizing a with
  | case1 => exact Runs.exactRun (Exec.loopNil (by rfl))
  | case2 l =>
    obtain ⟨s,hs,es⟩ := tailSingle l a
    have E : Exec (pick l (afterLow false) (afterLow true)) (readTail true (blank [l] a) 0 []) s (blank [] (false::l::a)) := by change Exec _ (wr (blank [l] a) 0 []) _ _;rw [wrBlank0];cases l <;> exact es
    have G := Exec.loopCons (show blank [l] a 0 = l::[] from rfl) E (Exec.loopNil (by rfl))
    exact ⟨_,by simp;omega,G⟩
  | case3 l h w ih =>
    obtain ⟨s,hs,es⟩ := tailB l h w a
    obtain ⟨t,ht,et⟩ := ih (h::l::a)
    have E : Exec (pick l (afterLow false) (afterLow true)) (readTail true (blank (l::h::w) a) 0 (h::w)) s (blank w (h::l::a)) := by change Exec _ (wr (blank _ a) 0 _) _ _;rw [wrBlank0]; cases l <;> exact es
    have G := Exec.loopCons (show blank (l::h::w) a 0 = l::h::w from rfl) E et
    exact ⟨(s+t)+1, by simp; omega, by simpa [prepare,packed,pairs,List.reverse_cons,stream,List.flatMap_append,List.append_assoc] using G⟩
end V7.SLU.Sqrt
