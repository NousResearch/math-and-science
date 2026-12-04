import Lemmas.SLTrialCurve
namespace V7.SL.Trial
open GuardNat
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
theorem bitsAt (r:ℕ) (i:ℕ) (h:i<r.bits.length) : r.bits[i]=r.testBit i := by
  induction r using Nat.binaryRec' generalizing i with
  | zero => simp at h
  | bit b r hr ih =>
    revert h;rw [Nat.bits_append_bit r b hr];intro h
    cases i with
    | zero => simp
    | succ i => simp only [List.getElem_cons_succ,Nat.testBit_bit_succ];apply ih
def downBits (r m:ℕ) : List Bool := ((List.range m).reverse).map (r.testBit ·)
theorem downSucc (r m:ℕ) : downBits r (m+1) = r.testBit m :: downBits r m := by simp [downBits,List.range_succ]
theorem downAll (r:ℕ) : downBits r (r.size-1) = r.bits.reverse.tail := by
  apply List.ext_getElem
  · simp [downBits,Nat.size_eq_bits_len]
  · intro i h1 h2;simp only [downBits,List.getElem_map,List.getElem_reverse,List.length_range,List.getElem_range,List.getElem_tail,Nat.size_eq_bits_len,bitsAt];congr 1;omega
-- 8=ascending odd-test cursor r, 10=remaining binary digits.
def bitPrep : Cmd := block [.lit 40 1,.set .sub 10 10 40,.set .pow2 41 10 10,.set .div 23 8 41,.lit 40 2,.set .mod 23 23 40]
def bitTick : Cmd := .seq bitPrep (.cond 48 curveCode .skip)
def scalarInit : Cmd := block [.set .copy 21 24 24,.set .copy 22 25 25,.set .len 10 8 8,.lit 40 1,.set .sub 10 10 40]
def scalar : Cmd := .seq scalarInit (.rep 10 bitTick)
theorem tickCount (v:Mem) : bitTick.eval v 10 = v 10-1 := by
  change (if bitPrep.eval v 48=0 then curveCode.eval (bitPrep.eval v) else bitPrep.eval v) 10 = _
  split <;> try rw [avoidsFrame curveCode (i:=10) (by decide)]
  all_goals unfold bitPrep;trialCalc
theorem tickRuns (v:Mem) : pointRead (bitTick.eval v) = (pointRead v >>= fun p => curve (v 0) (v 4) (v 20) (Qpt v) p ((v 8).testBit (v 10-1))) := by
  let w := bitPrep.eval v
  have hw (i:R) (h:avoids i bitPrep=true) : w i=v i := avoidsFrame _ h _
  have bit : decide (w 23 ≠ 0) = (v 8).testBit (v 10-1) := by
    dsimp only [w];unfold bitPrep;rw [Nat.testBit_eq_decide_div_mod_eq];trialCalc;congr 1;apply propext;omega
  change pointRead (if w 48=0 then curveCode.eval w else w) = _
  rw [hw 48 (by decide)];by_cases h:v 48=0
  · rw [ite_eq_left h,curveRuns,bit];simp (disch := decide) only [pointRead,ite_eq_left h,Ppt,Qpt,hw];rfl
  · simp (disch := decide) [h,pointRead,hw,Bind.bind,Except.bind]
theorem bitLoop (m:ℕ) (v:Mem) (h:v 10=m) : pointRead ((bitTick.eval^[m]) v) = (pointRead v >>= fun p => (downBits (v 8) m).foldlM (curve (v 0) (v 4) (v 20) (Qpt v)) p) := by
  induction m generalizing v with
  | zero => change pointRead v = _; cases pointRead v <;> rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply,ih _ (by rw [tickCount,h];omega),tickRuns,downSucc]
    simp only [Qpt];keepCells
    rw [h];simp [List.foldlM_cons,bind_assoc]
theorem scalarRuns (v:Mem) : pointRead (scalar.eval v) = (pointRead v >>= fun p => (v 8).bits.reverse.tail.foldlM (curve (v 0) (v 4) (v 20) p) p) := by
  let w := scalarInit.eval v
  change pointRead ((bitTick.eval^[w 10]) w) = _
  rw [bitLoop _ _ rfl];dsimp only [w];unfold scalarInit; simp only [pointRead,Ppt,Qpt];trialCalc
  rw [downAll];split <;> rfl
end V7.SL.Trial
