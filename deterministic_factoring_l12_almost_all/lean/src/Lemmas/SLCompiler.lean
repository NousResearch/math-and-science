import Lemmas.SLCost
namespace V7.SL.Machine
open Block
variable {k : ℕ}
/-- Each nested counted loop owns a private four-register bank. -/
def lanes (k : ℕ) : ℕ → ℕ | 0 => k+12 | d+1 => 4+lanes k d
def image (v : Vec k) : (d : ℕ) → Mem (lanes k d) | 0 => store 12 v | d+1 => Count.frame 0 (image v d)
def slot (i : Fin k) : (d : ℕ) → Fin (lanes k d) | 0 => i.castAdd 12 | d+1 => Fin.natAdd 4 (slot i d)
theorem image_get (v : Vec k) (i : Fin k) (d : ℕ) : image v d (slot i d)=(v i).bits := by
  induction d with | zero => exact store_left .. | succ d ih => exact (Fin.append_right ..).trans ih

def pad (c : Cmd (k+12)) : (d : ℕ) → Cmd (lanes k d)
  | 0 => c | d+1 => (pad c d).rename (Fin.natAdd 4)
theorem padRuns {c : Cmd (k+12)} {v w : Vec k} {b : ℕ} (h : Runs c (store 12 v) b (store 12 w)) (d : ℕ) : Runs (pad c d) (image v d) b (image w d) := by
  induction d with | zero => exact h | succ d ih => exact ih.leftFrame _

def depth : Stmt k → ℕ
  | .seq p q | .cond _ p q => max (depth p) (depth q)
  | .rep _ p => depth p + 1
  | _ => 0

theorem build (p : Stmt k) (d : ℕ) (enough : depth p ≤ d) : ∃ c : Cmd (lanes k d), ∀ v : Vec k, Runs c (image v d) (price p v) (image (p.eval v) d) := by
  induction p generalizing d with
  | skip => exact ⟨.nop,fun v => Runs.exactRun (Exec.nop _)⟩
  | lit i t => exact ⟨pad (SLU.setConst i t) d, fun v => padRuns (SLU.constRuns i t v) d⟩
  | set o i x y => exact ⟨pad (atom o i x y) d, fun v => padRuns (atomRuns o i x y v) d⟩
  | seq p q hp hq =>
    obtain ⟨a,A⟩ := hp d ((le_max_left ..).trans enough)
    obtain ⟨b,B⟩ := hq d ((le_max_right ..).trans enough)
    exact ⟨a.seq b,fun v => (A v).seq (B _)⟩
  | cond i p q hp hq =>
    obtain ⟨a,A⟩ := hp d ((le_max_left ..).trans enough)
    obtain ⟨b,B⟩ := hq d ((le_max_right ..).trans enough)
    refine ⟨.branch false (slot i d) a b b,?_⟩; intro v
    by_cases h : v i = 0
    · simp only [price,Stmt.eval,ite_eq_left h]; apply Runs.branchNil _ (A v);rw [image_get,h];rfl
    · simp only [price,Stmt.eval,ite_eq_right h]
      have hn : (v i).bits ≠ [] := by intro e;have H := Nat.size_pos.mpr (Nat.pos_of_ne_zero h);rw [←Nat.size_eq_bits_len,e] at H;exact (Nat.not_lt_zero _ H)
      obtain ⟨t,ts,H⟩ := List.exists_cons_of_ne_nil hn
      exact Runs.branchCons ((image_get v i d).trans H) (by simpa [pick,readTail] using B v)
  | rep i p hp =>
    cases d with
    | zero => change depth p+1 ≤ 0 at enough;omega
    | succ d =>
      obtain ⟨a,A⟩ := hp d (Nat.le_of_succ_le_succ enough)
      refine ⟨Count.repeatCmd (slot i d) a,fun v => ?_⟩
      apply Count.repeatRuns _ _ (v i) (fun j => image ((p.eval^[j]) v) d) (fun j => price p ((p.eval^[j]) v)) (image_get v i d)
      intro j _;rw [Function.iterate_succ_apply'];exact A _
end V7.SL.Machine
