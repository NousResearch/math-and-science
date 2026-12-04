import Lemmas.StackBinarySubtraction
namespace V7.Block
open Ripple
variable {k l : ℕ}
theorem Runs.rightFrame {c : Cmd k} {m n B} (h : Runs c m B n) (r : Mem l) : Runs (c.rename (Fin.castAdd l)) (Fin.append m r) B (Fin.append n r) := by
  obtain ⟨s,hs,hh⟩ := h
  refine ⟨s,hs,hh.rename (Fin.castAdd l) (fun u => Fin.append u r) (fun _ _ => Fin.append_left ..) ?_⟩
  intro u i v; funext j; refine Fin.addCases (fun t => ?_) (fun t => ?_) j
  · by_cases hi : t=i
    · subst t; simp [wr,Fin.append_left]
    · have h' := (Fin.castAdd_injective k l).ne hi; simp [wr,Function.update_of_ne hi,Function.update_of_ne h',Fin.append_left]
  · have h' : Fin.natAdd k t ≠ Fin.castAdd l i := by intro e; have := congrArg Fin.val e; simp at this; omega
    simp [wr,Function.update_of_ne h',Fin.append_right]
namespace Count
abbrev frame (x : ℕ) (payload : Mem k) : Mem (4+k) := Fin.append (mem x.bits [] [] []) payload
abbrev reg (k : ℕ) (i : Fin 4) := Fin.castAdd k i
def dec (k : ℕ) : Cmd (4+k) := ((Cmd.push 1 true).seq Ripple.sub).rename (Fin.castAdd k)
theorem decRuns (x : ℕ) (p : Mem k) : Runs (dec k) (frame (x+1) p) (8*(x+1).size+12) (frame x p) := by
  have h := Runs.exactRun (Exec.push (mem (x+1).bits [] [] []) 1 true)
  change Runs _ _ _ (wr (mem (x+1).bits [] [] []) 1 [true]) at h; rw [wr1] at h
  have g := Ripple.subRuns (x+1) 1
  have hg : ¬ x+1<1 := by omega
  simp only [decide_eq_false hg,Nat.add_sub_cancel] at g
  exact ((h.seq g).mono (by change 1 + (8*(x+1).size+7*1+4) ≤ _; omega)).rightFrame p
/-- The non-consuming test rechecks a binary register, not a unary fuel tape. -/
def loop (body : Cmd (4+k)) : Cmd (4+k) := let b := body.seq (dec k); .loop false (reg k 0) b b
theorem loopRuns {α : Type*} (body : Cmd (4+k)) (S : α → Mem k) (F : ℕ → α → α) (T B : ℕ) (ok : ∀ n < T, ∀ a, Runs body (frame (n+1) (S a)) B (frame (n+1) (S (F n a)))) (n : ℕ) (hn : n ≤ T) (a : α) : Runs (loop body) (frame n (S a)) (n*(B+8*n.size+13)+1) (frame 0 (S ((List.range n).reverse.foldl (fun u j => F j u) a))) := by
  induction n generalizing a with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,List.range_zero,List.reverse_nil,List.foldl_nil]
    exact Runs.exactRun (Exec.loopNil (Fin.append_left _ _ (0 : Fin 4)))
  | succ n ih =>
    have hb := (ok n (by omega) a).seq (decRuns n _)
    obtain ⟨s,hs,es⟩ := hb
    obtain ⟨t,ht,et⟩ := ih (by omega) (F n a)
    have nz : (n+1).bits ≠ [] := by intro e; have hpos := Nat.size_pos.mpr (Nat.zero_lt_succ n); rw [←Nat.size_eq_bits_len,e] at hpos; simp at hpos
    obtain ⟨b,bs,hw⟩ := List.exists_cons_of_ne_nil nz
    have hbit : frame (n+1) (S a) (reg k 0) = b::bs := (Fin.append_left ..).trans hw
    have stepExec : Exec (pick b (body.seq (dec k)) (body.seq (dec k))) (readTail false (frame (n+1) (S a)) (reg k 0) bs) s (frame n (S (F n a))) := by simpa [pick,readTail] using es
    have H := Exec.loopCons hbit stepExec et
    have hz : n.size ≤ (n+1).size := Nat.size_le_size (by omega)
    have hm : n*(B+8*n.size+13) ≤ n*(B+8*(n+1).size+13) := Nat.mul_le_mul_left n (by omega)
    refine ⟨s+t+1,?_,?_⟩
    · rw [Nat.succ_mul]; omega
    · simpa only [loop,List.range_succ,List.reverse_append,List.foldl_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.foldl_cons,List.foldl_nil] using H
end Count
end V7.Block
