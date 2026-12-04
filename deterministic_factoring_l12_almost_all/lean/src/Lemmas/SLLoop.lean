import Lemmas.StackCountedLoop
import Lemmas.StackMultiplicationCopy
namespace V7.Block.Count
variable {k : ℕ} {α : Type*}
/-- A concrete loop only needs the body contract on the forward trajectory. -/
theorem traceRuns (body : Cmd (4+k)) (n : ℕ) (a : ℕ → Mem k) (cost : ℕ → ℕ)
    (step : ∀ i < n, Runs body (frame (n-i) (a i)) (cost i) (frame (n-i) (a (i+1)))) :
    Runs (loop body) (frame n (a 0)) ((∑ i ∈ Finset.range n, cost i) + n*(8*n.size+13)+1) (frame 0 (a n)) := by
  induction n generalizing a cost with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_mul, Nat.zero_add]
    exact Runs.exactRun (Exec.loopNil (Fin.append_left _ _ (0 : Fin 4)))
  | succ n ih =>
    have hb := step 0 (Nat.zero_lt_succ n)
    simp only [Nat.sub_zero, Nat.zero_add] at hb
    obtain ⟨s,hs,es⟩ := hb.seq (decRuns n _)
    have tail := ih (fun i => a (i+1)) (fun i => cost (i+1)) (fun i hi => by
      simpa only [Nat.succ_sub_succ_eq_sub] using step (i+1) (by omega))
    obtain ⟨t,ht,et⟩ := tail
    have nz : (n+1).bits ≠ [] := by
      intro h; have p := Nat.size_pos.mpr (Nat.zero_lt_succ n)
      rw [←Nat.size_eq_bits_len,h] at p; simp at p
    obtain ⟨b,bs,hw⟩ := List.exists_cons_of_ne_nil nz
    have bit : frame (n+1) (a 0) (reg k 0) = b::bs := (Fin.append_left ..).trans hw
    have bodyExec : Exec (pick b (body.seq (dec k)) (body.seq (dec k))) (readTail false (frame (n+1) (a 0)) (reg k 0) bs) s (frame n (a 1)) := by simpa [pick,readTail] using es
    refine ⟨s+t+1,?_,Exec.loopCons bit bodyExec et⟩
    have hz : n.size ≤ (n+1).size := Nat.size_le_size (by omega)
    have hm : n*(8*n.size+13) ≤ n*(8*(n+1).size+13) := Nat.mul_le_mul_left n (by omega)
    rw [Finset.sum_range_succ',Nat.succ_mul]; omega
/-- Pure state after the first `i` ascending source iterations. -/
abbrev stateAt (F : ℕ → α → α) (x : α) (i : ℕ) := (List.range i).foldl (fun u j => F j u) x
private theorem atSucc (F : ℕ → α → α) (x : α) (i : ℕ) : stateAt F x (i+1) = F i (stateAt F x i) := by simp [stateAt,List.range_succ]
/-- Indexed invariants need only hold on reachable states, with state-dependent body costs. -/
theorem invariantTraceRuns (body : Cmd (4+k)) (n : ℕ) (S : α → Mem k) (F : ℕ → α → α)
    (I : ℕ → α → Prop) (cost : ℕ → α → ℕ) (x : α) (start : I 0 x)
    (step : ∀ i < n, ∀ u, I i u → I (i+1) (F i u) ∧
      Runs body (frame (n-i) (S u)) (cost i u) (frame (n-i) (S (F i u)))) :
    I n (stateAt F x n) ∧ Runs (loop body) (frame n (S x))
      ((∑ i ∈ Finset.range n, cost i (stateAt F x i)) + n*(8*n.size+13)+1) (frame 0 (S (stateAt F x n))) := by
  have inv : ∀ i ≤ n, I i (stateAt F x i) := by
    intro i hi; induction i with
    | zero => exact start
    | succ i ih => rw [atSucc]; exact (step i (by omega) _ (ih (by omega))).1
  refine ⟨inv n le_rfl,traceRuns body n (fun i => S (stateAt F x i)) (fun i => cost i (stateAt F x i)) ?_⟩
  intro i hi; rw [atSucc]; exact (step i hi _ (inv i hi.le)).2
/-- Uniform-cost corollary, without strengthening the invariant to all states. -/
theorem invariantRuns (body : Cmd (4+k)) (n B : ℕ) (S : α → Mem k) (F : ℕ → α → α)
    (I : ℕ → α → Prop) (x : α) (start : I 0 x)
    (step : ∀ i < n, ∀ u, I i u → I (i+1) (F i u) ∧
      Runs body (frame (n-i) (S u)) B (frame (n-i) (S (F i u)))) :
    I n (stateAt F x n) ∧ Runs (loop body) (frame n (S x)) (n*(B+8*n.size+13)+1) (frame 0 (S (stateAt F x n))) := by
  simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,Nat.mul_add,Nat.add_assoc] using
    invariantTraceRuns body n S F I (fun _ _ => B) x start step
end V7.Block.Count
namespace V7.Block
variable {k l : ℕ}
/-- Embed a payload command to the right of an arbitrary unchanged prefix. -/
theorem Runs.leftFrame {c : Cmd k} {m n B} (h : Runs c m B n) (r : Mem l) :
    Runs (c.rename (Fin.natAdd l)) (Fin.append r m) B (Fin.append r n) := by
  obtain ⟨s,hs,hh⟩ := h
  refine ⟨s,hs,hh.rename (Fin.natAdd l) (fun u => Fin.append r u) (fun _ _ => Fin.append_right ..) ?_⟩
  intro u i v; funext j; refine Fin.addCases (fun t => ?_) (fun t => ?_) j
  · have h' : Fin.castAdd k t ≠ Fin.natAdd l i := by intro e; have := congrArg Fin.val e; simp at this; omega
    simp [wr,Function.update_of_ne h',Fin.append_left]
  · by_cases hi : t=i
    · subst t; simp [wr,Fin.append_right]
    · have h' := (Fin.natAdd_injective k l).ne hi; simp [wr,Function.update_of_ne hi,Function.update_of_ne h',Fin.append_right]
namespace Count
private theorem srcNe (j : Fin k) (t : Fin 4) : Fin.natAdd 4 j ≠ reg k t := by
  intro e; have := congrArg Fin.val e; simp [reg] at this; omega
/-- Copy the initial bound out of the payload; the body may subsequently overwrite its source. -/
def repeatCmd (j : Fin k) (body : Cmd k) : Cmd (4+k) :=
  (copy (Fin.natAdd 4 j) (reg k 0) (reg k 1)).seq (loop (body.rename (Fin.natAdd 4)))
private theorem initRuns (j : Fin k) (a : Mem k) (n : ℕ) (h : a j = n.bits) :
    Runs (copy (Fin.natAdd 4 j) (reg k 0) (reg k 1)) (frame 0 a) (5*n.size+2) (frame n a) := by
  have tmp : frame 0 a (reg k 1) = [] := Fin.append_left ..
  have dst : frame 0 a (reg k 0) = [] := Fin.append_left ..
  have src : frame 0 a (Fin.natAdd 4 j) = n.bits := (Fin.append_right ..).trans h
  have neq : reg k 0 ≠ reg k 1 := (Fin.castAdd_injective 4 k).ne (by decide)
  have H := copyRuns _ _ _ (srcNe j 0) (srcNe j 1) neq (frame 0 a) tmp
  rw [src,dst,List.append_nil,Nat.size_eq_bits_len] at H
  have set : wr (frame 0 a) (reg k 0) n.bits = frame n a := by
    funext z; refine Fin.addCases (fun i => ?_) (fun i => ?_) z
    · fin_cases i <;> simp [reg,frame,wr,Fin.append_left,Ripple.mem]
    · simp [wr,Function.update_of_ne (srcNe i 0),frame,Fin.append_right]
  rwa [set] at H
abbrev repeatBound (n : ℕ) (cost : ℕ → ℕ) := (5*n.size+2) + ((∑ i ∈ Finset.range n, cost i) + n*(8*n.size+13)+1)
theorem repeatRuns (j : Fin k) (body : Cmd k) (n : ℕ) (a : ℕ → Mem k) (cost : ℕ → ℕ)
    (bound : a 0 j = n.bits) (step : ∀ i < n, Runs body (a i) (cost i) (a (i+1))) :
    Runs (repeatCmd j body) (frame 0 (a 0)) (repeatBound n cost) (frame 0 (a n)) :=
  (initRuns j (a 0) n bound).seq (traceRuns _ n a cost (fun i hi => (step i hi).leftFrame _))
/-- Use a noncontiguous private bank and carry untouched ambient registers. -/
theorem repeatEmbedRuns (f : Fin (4+k) ↪ Fin l) (m : Mem l) (j : Fin k) (body : Cmd k)
    (n : ℕ) (a : ℕ → Mem k) (cost : ℕ → ℕ)
    (clean : ∀ t, m (f (reg k t)) = []) (live : ∀ t, m (f (Fin.natAdd 4 t)) = a 0 t)
    (bound : a 0 j = n.bits) (step : ∀ i < n, Runs body (a i) (cost i) (a (i+1))) :
    Runs ((repeatCmd j body).rename f) m (repeatBound n cost) (mix f m (frame 0 (a n))) := by
  have eq : mix f m (frame 0 (a 0)) = m := by
    funext z; by_cases hz : ∃ t, f t = z
    · obtain ⟨t,rfl⟩ := hz; rw [mix_get]; refine Fin.addCases (fun u => ?_) (fun u => ?_) t
      · rw [clean u,frame,Fin.append_left]; fin_cases u <;> rfl
      · exact (Fin.append_right ..).trans (live u).symm
    · simp [mix,hz]
  simpa only [eq] using (repeatRuns j body n a cost bound step).embed f m
/-- Repeat with an indexed source invariant; read the trip count only on entry. -/
theorem repeatInvariantRuns {α : Type*} (j : Fin k) (body : Cmd k) (n : ℕ) (S : α → Mem k) (F : ℕ → α → α)
    (I : ℕ → α → Prop) (cost : ℕ → α → ℕ) (x : α) (start : I 0 x) (bound : S x j = n.bits)
    (step : ∀ i < n, ∀ u, I i u → I (i+1) (F i u) ∧ Runs body (S u) (cost i u) (S (F i u))) :
    I n (stateAt F x n) ∧ Runs (repeatCmd j body) (frame 0 (S x))
      (repeatBound n (fun i => cost i (stateAt F x i))) (frame 0 (S (stateAt F x n))) := by
  have inv : ∀ i ≤ n, I i (stateAt F x i) := by
    intro i hi; induction i with
    | zero => exact start
    | succ i ih => rw [atSucc]; exact (step i (by omega) _ (ih (by omega))).1
  refine ⟨inv n le_rfl,repeatRuns j body n (fun i => S (stateAt F x i)) _ bound ?_⟩
  intro i hi; rw [atSucc]; exact (step i hi _ (inv i hi.le)).2
/-- Two nested loops with a different inner trip count on each outer entry. -/
theorem nestedRepeatRuns (outer inner : Fin k) (body : Cmd k) (n : ℕ) (len : ℕ → ℕ)
    (a : ℕ → ℕ → Mem k) (cost : ℕ → ℕ → ℕ) (bound : a 0 0 outer = n.bits)
    (innerBound : ∀ i < n, a i 0 inner = (len i).bits)
    (step : ∀ i < n, ∀ j < len i, Runs body (a i j) (cost i j) (a i (j+1)))
    (next : ∀ i < n, a i (len i) = a (i+1) 0) :
    Runs (repeatCmd (Fin.natAdd 4 outer) (repeatCmd inner body)) (frame 0 (frame 0 (a 0 0)))
      (repeatBound n (fun i => repeatBound (len i) (cost i))) (frame 0 (frame 0 (a n 0))) := by
  apply repeatRuns _ _ n (fun i => frame 0 (a i 0)) _ ((Fin.append_right ..).trans bound)
  intro i hi; rw [←next i hi]; exact repeatRuns inner body (len i) (a i) (cost i) (innerBound i hi) (step i hi)
end Count
end V7.Block
