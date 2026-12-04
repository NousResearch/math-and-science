import Lemmas.StackRippleTable
namespace V7.Block.Ripple
variable {α : Type*}
/-- Induction rule for both padded binary input scans, independent of digit table. -/
theorem scanInvariant (T : Table) (I : List Bool → List Bool → Acc → α) (step : ∀ a xs b ys s, I (a::xs) (b::ys) s = I xs ys (tick T a b s)) (left : ∀ a xs s, I (a::xs) [] s = I xs [] (tick T a false s)) (right : ∀ b ys s, I [] (b::ys) s = I [] ys (tick T false b s)) (x y s) : I x y s = I [] [] (scan T x y s) := by
  have hy (ys : List Bool) (t : Acc) : I [] ys t = I [] [] (passY T ys t) := by
    induction ys generalizing t with | nil => rfl | cons b ys ih => exact (right ..).trans (ih _)
  induction x generalizing y s with
  | nil => exact hy y s
  | cons a xs ih => cases y with | nil => exact (left ..).trans (ih ..) | cons b ys => exact (step ..).trans (ih ..)
abbrev shift (r : List Bool) (n : ℕ) := r.foldl (fun u b => Nat.bit b u) n
abbrev pending (x y : List Bool) (s : Acc) := shift s.1 (value x + value y + s.2.toNat)
theorem addScan (x y : List Bool) : let p := scan addDigit x y ([],false); value x + value y = shift p.1 p.2.toNat := by
  suffices H : pending x y ([],false) = pending [] [] (scan addDigit x y ([],false)) by simpa [pending,shift,value] using H
  refine scanInvariant addDigit pending ?_ ?_ ?_ x y ([],false)
  · intro a xs b ys s; rcases s with ⟨r,c⟩; apply congrArg (shift r); cases a <;> cases b <;> cases c <;> simp [value,tick,addDigit,Nat.bit_val] <;> omega
  · intro a xs s; rcases s with ⟨r,c⟩; apply congrArg (shift r); cases a <;> cases c <;> simp [value,tick,addDigit,Nat.bit_val] <;> omega
  · intro b ys s; rcases s with ⟨r,c⟩; apply congrArg (shift r); cases b <;> cases c <;> simp [value,tick,addDigit,Nat.bit_val] <;> omega
abbrev sizeWeight (xs ys : List Bool) (a : Acc) : ℕ := xs.length+ys.length+a.1.length
theorem scanLength (T : Table) (x y : List Bool) : (scan T x y ([],false)).1.length ≤ x.length + y.length := by
  have hY (ys : List Bool) (a : Acc) : (passY T ys a).1.length = ys.length + a.1.length := by
    induction ys generalizing a with | nil => simp [passY] | cons b bs ih => rw [passY,ih]; simp [tick]; omega
  have hX (xs ys : List Bool) (a : Acc) : sizeWeight [] (passX T xs ys a).1 (passX T xs ys a).2 ≤ sizeWeight xs ys a := by
    induction xs generalizing ys a with
    | nil => exact le_rfl
    | cons b xs ih => exact (ih ys.tail (tick T b (ys.headD false) a)).trans (by cases ys <;> simp [sizeWeight,tick] <;> omega)
  simpa [scan,hY,sizeWeight] using hX x y ([],false)
def seed : Cmd 4 := .branch true 3 .nop (.push 0 true) (.push 0 true)
theorem seedRuns (r : List Bool) (b : Bool) : Runs seed (mem [] [] r (flag b)) 2 (mem b.toNat.bits [] r []) := by
  cases b
  · exact Runs.branchNil (by rfl) (Runs.exactRun (.nop _))
  · apply Runs.branchCons (v := true) (vs := []) (by rfl); change Runs (.push 0 true) (wr (mem [] [] r [true]) 3 []) 1 _; rw [wr3]; have h := Runs.exactRun (Exec.push (mem [] [] r []) 0 true); change Runs _ _ _ (wr _ 0 [true]) at h; rwa [wr0] at h
def add : Cmd 4 := .seq (raw addDigit) (.seq seed (horner 2 0))
theorem addRuns (x y : ℕ) : Runs add (mem x.bits y.bits [] []) (8*x.size+7*y.size+5) (mem (x+y).bits [] [] []) := by
  let p := scan addDigit x.bits y.bits ([],false)
  have h := rawRuns addDigit x.bits y.bits ([],false)
  have e := seedRuns p.1 p.2
  have g := hornerRuns (2 : Fin 4) 0 (by decide) (mem p.2.toNat.bits [] p.1 []) p.2.toNat rfl
  change Runs _ _ (3*p.1.length+1) (wr (wr (mem p.2.toNat.bits [] p.1 []) 0 (shift p.1 p.2.toNat).bits) 2 []) at g
  rw [wr0,wr2] at g
  have he : x+y = shift p.1 p.2.toNat := by simpa only [valueBits] using addScan x.bits y.bits
  rw [←he] at g
  have bound := scanLength addDigit x.bits y.bits; change p.1.length ≤ _ at bound
  simp only [Nat.size_eq_bits_len] at h bound
  exact (h.seq (e.seq g)).mono (by omega)
end V7.Block.Ripple
