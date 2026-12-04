import Lemmas.StackStreamFold
namespace V7.Block
variable {k : ℕ}
/-- Nonempty/empty branch; both possible leading bits run the identical nonempty arm. -/
abbrev testEmpty (i : Fin k) (e n : Cmd k) : Cmd k := .branch false i e n n
theorem testEmptyRuns (i : Fin k) (e n : Cmd k) (m r : Mem k) (s : ℕ) (h : Runs (if m i = [] then e else n) m s r) : Runs (testEmpty i e n) m (s+1) r := by
  cases hm : m i with
  | nil => exact Runs.branchNil hm (by simpa [hm] using h)
  | cons b bs => apply Runs.branchCons hm; simpa [hm,pick,readTail] using h
abbrev consBit (i : Fin k) : Bool → Cmd k
 | true => .push i true | false => testEmpty i .nop (.push i false)
theorem consBitRuns (i : Fin k) (v : Bool) (x : ℕ) (m : Mem k) (h : m i = x.bits) : Runs (consBit i v) m 2 (wr m i (Nat.bit v x).bits) := by
  cases v with
  | true =>
    rw [Nat.bits_append_bit _ _ (by simp),← h]; exact (Runs.exactRun (.push m i true)).mono (by decide)
  | false =>
    apply testEmptyRuns _ _ _ _ _ 1
    by_cases hx : x = 0
    · subst x; have hm : m i = [] := h; rw [ite_eq_left hm]; change Runs .nop m 1 (Function.update m i []); rw [←hm,Function.update_eq_self]; exact Runs.exactRun (.nop m)
    · have hp := Nat.size_pos.mpr (Nat.pos_of_ne_zero hx)
      have hn : m i ≠ [] := by intro hh; rw [←Nat.size_eq_bits_len,h.symm,hh] at hp; simp at hp
      rw [ite_eq_right hn,Nat.bits_append_bit _ _ (by tauto),←h]; exact Runs.exactRun (.push m i false)
abbrev horner (i j : Fin k) : Cmd k := .loop true i (consBit j false) (consBit j true)
theorem hornerRuns (i j : Fin k) (hij : i ≠ j) (m : Mem k) (x : ℕ) (hj : m j = x.bits) : Runs (horner i j) m (3*(m i).length+1) (wr (wr m j ((m i).foldl (fun u b => Nat.bit b u) x).bits) i []) := by
  let S := fun (bs : List Bool) (a : ℕ) => wr (wr m j a.bits) i bs
  have h := scanFold i (consBit j false) (consBit j true) S (fun a b => Nat.bit b a) 2 (by simp [S,wr]) (by
    intro b bs a
    have H := consBitRuns j b a (S bs a) (by simp [S,wr,Function.update_of_ne hij.symm]);
    have hb : pick b (consBit j false) (consBit j true) = consBit j b := by cases b <;> rfl
    rw [hb]; simpa [S,wr,Function.update_idem,Function.update_comm hij] using H) (m i) x
  simpa [S,wr,←hj,Function.update_eq_self] using h
abbrev value (bs : List Bool) := bs.foldr Nat.bit 0
@[simp] theorem valueBits (x : ℕ) : value x.bits = x := by
  induction x using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih => rw [Nat.bits_append_bit _ _ hn]; exact congrArg (Nat.bit b) ih
end V7.Block
