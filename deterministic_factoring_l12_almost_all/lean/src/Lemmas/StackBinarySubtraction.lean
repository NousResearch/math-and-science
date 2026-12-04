import Lemmas.StackBinaryAddition
namespace V7.Block.Ripple
abbrev zshift (r : List Bool) (n : ℤ) := r.foldl (fun (u : ℤ) b => 2*u+(b.toNat : ℤ)) n
abbrev debt (x y : List Bool) (s : Acc) := zshift s.1 ((value x : ℤ) - value y - s.2.toNat)
theorem subScan (x y : List Bool) : let p := scan subDigit x y ([],false); (value x : ℤ) - value y = zshift p.1 (-(p.2.toNat : ℤ)) := by
  suffices H : debt x y ([],false) = debt [] [] (scan subDigit x y ([],false)) by simpa [debt,zshift,value] using H
  refine scanInvariant subDigit debt ?_ ?_ ?_ x y ([],false)
  · intro a xs b ys s; rcases s with ⟨r,c⟩; apply congrArg (zshift r); cases a <;> cases b <;> cases c <;> simp [value,tick,subDigit,Nat.bit_val] <;> omega
  · intro a xs s; rcases s with ⟨r,c⟩; apply congrArg (zshift r); cases a <;> cases c <;> simp [value,tick,subDigit,Nat.bit_val] <;> omega
  · intro b ys s; rcases s with ⟨r,c⟩; apply congrArg (zshift r); cases b <;> cases c <;> simp [value,tick,subDigit,Nat.bit_val] <;> omega
theorem zshift_neg (r : List Bool) (n : ℤ) (hn : n < 0) : zshift r n < 0 := by
  induction r generalizing n with | nil => exact hn | cons b bs ih => apply ih; cases b <;> simp <;> omega
theorem zshift_nat (r : List Bool) (n : ℕ) : zshift r n = (shift r n : ℕ) := by
  induction r generalizing n with | nil => rfl | cons b bs ih => change zshift bs (2*(n:ℤ)+b.toNat) = (shift bs (Nat.bit b n) : ℤ); rw [←ih]; congr 1; simp [Nat.bit_val]
abbrev finishSub : Cmd 4 := testEmpty 3 (horner 2 0) (clear 2)
def sub : Cmd 4 := .seq (raw subDigit) finishSub
theorem subRuns (x y : ℕ) : Runs sub (mem x.bits y.bits [] []) (8*x.size+7*y.size+4) (mem (x-y).bits [] [] (flag (decide (x<y)))) := by
  let p := scan subDigit x.bits y.bits ([],false)
  have h := rawRuns subDigit x.bits y.bits ([],false)
  have eqn : (x:ℤ)-y = zshift p.1 (-(p.2.toNat : ℤ)) := by simpa only [valueBits] using subScan x.bits y.bits
  have bound := scanLength subDigit x.bits y.bits; change p.1.length ≤ _ at bound
  simp only [Nat.size_eq_bits_len] at h bound
  have g : Runs finishSub (mem [] [] p.1 (flag p.2)) (3*p.1.length+2) (mem (x-y).bits [] [] (flag (decide (x<y)))) := by
    apply testEmptyRuns _ _ _ _ _ (3*p.1.length+1)
    cases hc : p.2 with
    | false =>
      have hn : (x:ℤ)-y = (shift p.1 0 : ℕ) := by rw [eqn,hc]; exact zshift_nat _ 0
      have hg : ¬ x<y := by omega
      have hd : x-y = shift p.1 0 := by omega
      simp only [decide_eq_false hg]; change Runs (horner 2 0) (mem [] [] p.1 []) _ _
      have v := hornerRuns (2 : Fin 4) 0 (by decide) (mem [] [] p.1 []) 0 rfl
      change Runs _ _ _ (wr (wr (mem [] [] p.1 []) 0 (shift p.1 0).bits) 2 []) at v
      rw [wr0,wr2,←hd] at v; exact v
    | true =>
      have hn : (x:ℤ)-y < 0 := by rw [eqn,hc]; exact zshift_neg _ _ (by decide)
      have hg : x<y := by omega
      have hd : x-y=0 := by omega
      simp only [decide_eq_true hg,hd]; change Runs (clear 2) (mem [] [] p.1 [true]) _ _
      have v := clearRuns (2 : Fin 4) (mem [] [] p.1 [true]); change Runs _ _ (2*p.1.length+1) (wr (mem [] [] p.1 [true]) 2 []) at v; rw [wr2] at v; exact v.mono (by omega)
  exact (h.seq g).mono (by omega)
end V7.Block.Ripple
