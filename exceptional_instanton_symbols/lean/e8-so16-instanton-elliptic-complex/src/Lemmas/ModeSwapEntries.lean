import Lemmas.ModeSwap
namespace E8So16InstantonComplex
private def dex (k : Sw) (a : ℕ) := if a=k.val then k.val+1 else if a=k.val+1 then k.val else a
def swMate (k : Sw) (g : Fin 120) : Fin 120 := if g.val < 8 then Fin.ofNat 120 (dex k g.val) else
  let (a,b) := pairs28.getD ((g.val-8)/4) (0,1); let i := dex k a; let j := dex k b; let t := (g.val-8)%4
  Fin.ofNat 120 (8+4*(pairs28.idxOf (min i j,max i j))+(if j < i ∧ t < 2 then 1-t else t))
def swFactor (k : Sw) (g : Fin 120) : ℤ := if g.val ≥ 8 ∧ (g.val-8)%4 ≥ 2 ∧ pairs28.getD ((g.val-8)/4) (0,1) = (k.val,k.val+1) then 1 else -1
private def chk (k : Sw) (g : Fin 120) (y : ℕ) : Bool :=
  let u := swMate k g; let x := symRow u y
  decide (x < 256 ∧ swBit k x = symRow g (swBit k y) ∧ swSgn k x * swSgn k y * symCharacter g (BitVec.ofNat 8 (swBit k y)) = swFactor k g * symCharacter u (BitVec.ofNat 8 y))
private def batch (k : Sw) (b : Fin 15) := (List.range 8).all fun l => (List.range 256).all fun y => chk k (Fin.ofNat 120 (8*b.val+l)) y
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
private lemma c0 (b : Fin 15) : batch 0 b = true := by fin_cases b <;> decide +kernel
private lemma c1 (b : Fin 15) : batch 1 b = true := by fin_cases b <;> decide +kernel
private lemma c2 (b : Fin 15) : batch 2 b = true := by fin_cases b <;> decide +kernel
private lemma c3 (b : Fin 15) : batch 3 b = true := by fin_cases b <;> decide +kernel
private lemma c4 (b : Fin 15) : batch 4 b = true := by fin_cases b <;> decide +kernel
private lemma c5 (b : Fin 15) : batch 5 b = true := by fin_cases b <;> decide +kernel
private lemma c6 (b : Fin 15) : batch 6 b = true := by fin_cases b <;> decide +kernel
private lemma cert (k : Sw) (b : Fin 15) : batch k b = true := by
  fin_cases k
  · exact c0 b
  · exact c1 b
  · exact c2 b
  · exact c3 b
  · exact c4 b
  · exact c5 b
  · exact c6 b
private lemma ok (k : Sw) (g : Fin 120) (y : ℕ) (hy : y < 256) : chk k g y = true := by
  let b : Fin 15 := ⟨g.val/8,by omega⟩
  have h := List.all_eq_true.mp (cert k b) (g.val%8) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have u := List.all_eq_true.mp h y (List.mem_range.mpr hy)
  change chk k (Fin.ofNat 120 (8*b.val+g.val%8)) y = true at u
  have e : Fin.ofNat 120 (8*b.val+g.val%8) = g := by apply Fin.ext; simp [b,Nat.div_add_mod]
  rwa [e] at u
private lemma swTwice : ∀ (k : Sw) (y : Fin 256), swBit k (swBit k y.val) = y.val := by decide +kernel
lemma swEntry (k : Sw) (g : Fin 120) (i j : Fin 128) : swSgn k (splitMask i) * swSgn k (splitMask j) * symEntry g (splitMask (swIdx k i)) (splitMask (swIdx k j)) = swFactor k g * symEntry (swMate k g) (splitMask i) (splitMask j) := by
  have hc := of_decide_eq_true (ok k g (splitMask j) (symMask_lt j))
  change symRow (swMate k g) (splitMask j) < 256 ∧ swBit k (symRow (swMate k g) (splitMask j)) = symRow g (swBit k (splitMask j)) ∧ _ at hc
  have hiff : swBit k (splitMask i) = symRow g (swBit k (splitMask j)) ↔ splitMask i = symRow (swMate k g) (splitMask j) := by
    rw [← hc.2.1]; constructor
    · intro h; exact (swTwice k ⟨_,symMask_lt i⟩).symm.trans ((congrArg (swBit k) h).trans (swTwice k ⟨_,hc.1⟩))
    · exact congrArg (swBit k)
  rw [symCharacter_entry,symCharacter_entry,swMask,swMask]
  simp only [hiff]; split_ifs with h
  · rw [h]; exact hc.2.2
  · simp
end E8So16InstantonComplex
