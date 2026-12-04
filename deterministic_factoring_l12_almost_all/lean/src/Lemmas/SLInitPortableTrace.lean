import Lemmas.SLInitPortableCode
namespace V7.SL.InitPortable
open V7.SL.Init (sqrtRoundWidth argWidth)
theorem iterBounds (v:R) (x:ℕ) (k:ℕ) (h80 : v 80=x) (h85 : v 85=2) (hl : v 81 ≤ x+1) (hh : v 82 ≤ x+1) : let w := step.eval^[k] v; w 80=x ∧ w 85=2 ∧ w 81 ≤ x+1 ∧ w 82 ≤ x+1 := by
  induction k generalizing v with
  | zero => exact ⟨h80,h85,hl,hh⟩
  | succ k ih =>
    dsimp only
    rw [Function.iterate_succ_apply]
    have hm : mid v ≤ x+1 := by simp only [mid,h85];omega
    apply ih
    · exact (step_frame v 80 (by decide) (by decide) (by decide) (by decide)).trans h80
    · exact (step_frame v 85 (by decide) (by decide) (by decide) (by decide)).trans h85
    · rw [step_lo];split <;> assumption
    · rw [step_hi];split <;> assumption
theorem sqrtTraceWidth (v:R) (k:ℕ) : let x := v 80; let w := step.eval^[k] (prep.eval v); w 80=x ∧ w 85=2 ∧ w 81 ≤ x+1 ∧ w 82 ≤ x+1 ∧ (w 81+w 82).size ≤ x.size+2 ∧ (mid w * mid w).size ≤ 2*(x.size+1) := by
  dsimp only
  obtain ⟨rad,two,lo,hi⟩ := iterBounds (prep.eval v) (v 80) k (by port_prep) (by port_prep) (by port_prep <;> omega) (by port_prep <;> omega)
  obtain ⟨_,sum,sq⟩ := sqrtRoundWidth (v 80) _ _ lo hi
  exact ⟨rad,two,lo,hi,sum,by simpa only [mid,two] using sq⟩
def ticks : Code → R → ℕ
  | .lit .., _ => 1
  | .set .., _ => 1
  | .seq a b, v => ticks a v + ticks b (a.eval v)
  | .cond i a b, v => 1 + if v i=0 then ticks a v else ticks b v
  | .rep i a, v => 1 + ∑ j ∈ Finset.range (v i), ticks a (a.eval^[j] v)
lemma ticks_step (v:R) : ticks step v=6 := by simp [step,ticks]
lemma ticks_sqrt (v:R) : ticks sqrtProg v=6+6*(v 80).size := by
  have h : prep.eval v 86 = (v 80).size := by port_prep
  simp only [sqrtProg,ticks,ticks_step,h,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
  simp [prep,ticks];omega
lemma ticks_pre (v:R) : ticks preCode v=7+6*(v 0).size := by simp +decide only [preCode,ticks,ticks_sqrt,eSet,IOp.val,ite_true];omega
lemma ticks_arg (v:R) : ticks argCode v=10+6*((v 0).size*(v 0).size.size).size := by simp +decide only [argCode,ticks,ticks_sqrt,eSet,IOp.val,ite_true,ite_false];omega
theorem ticksExact (D : ℕ) (v:R) : ticks (initProg D) v = 23+6*((v 0).size+((v 0).size*(v 0).size.size).size) := by
  have p := (preSpec v).1
  simp only [initProg,ticks,ticks_pre,ticks_arg,p,cutCode,hCode];omega
theorem ticksBound (D : ℕ) (v:R) : ticks (initProg D) v ≤ 23*((v 0).size+1) := by rw [ticksExact];have := argWidth (v 0).size;omega
end V7.SL.InitPortable
