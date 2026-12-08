import Lemmas.Q4CheckpointOracle
namespace E6Sp4InstantonComplex.Q4Checkpoint
open ThreeEC
private def Sound (t : Tab) := ∀ k r, t[k]? = some r → rowGood k r = true
private theorem sound_commit {birth : ℕ → ℕ} {A : ℕ → Act} {i : ℕ} {t : Tab} (h : Sound t)
    (hv : valid birth i (A i) = true) : Sound (commit t (A i)) := by
  cases e : A i with
  | none => exact h
  | some p =>
    obtain ⟨j,q⟩ := p
    have H := (Bool.and_eq_true_iff.mp (by simpa only [e,valid] using hv)).2
    intro k r hr
    by_cases hj : j=k
    · subst k; have hqr : q=r := by simpa [commit] using hr
      simpa [hqr] using H
    · apply h k r; simpa [commit,Std.TreeMap.getElem?_insert,compare_eq_iff_eq,hj] using hr
private theorem size_commit {birth : ℕ → ℕ} {A : ℕ → Act} {i : ℕ} {t : Tab}
    (h : ∀ k, t[k]? = view birth A i k) (hv : valid birth i (A i) = true) :
    (commit t (A i)).size = t.size + (if (A i).isSome then 1 else 0) := by
  cases e : A i with
  | none => simp [commit]
  | some p =>
    obtain ⟨k,q⟩ := p
    have H : birth k=i := of_decide_eq_true (Bool.and_eq_true_iff.mp (by simpa only [e,valid] using hv)).1
    have hn : t[k]? = none := by simp [h,view,H]
    simp [commit,Std.TreeMap.size_insert,Std.TreeMap.contains_eq_isSome_getElem?,hn]
private theorem build_rows {α : Type} (f : ℕ) (row : α → Row) (birth : ℕ → ℕ) (A : ℕ → Act) (xs : List α) (i : ℕ) (t : Tab)
    (h : ∀ k, t[k]? = view birth A i k) (hg : Sound t)
    (hc : ∀ (n : ℕ) (hn : n < xs.length), rowCheck f birth A (i+n) (row xs[n]) = true) :
    ∃ u, build f t (xs.map row) = some u ∧ Sound u ∧
      u.size = t.size + (List.range' i xs.length).countP (fun n => (A n).isSome) := by
  induction xs generalizing i t with
  | nil => exact ⟨t,rfl,hg,by simp⟩
  | cons x xs ih =>
    have hx : rowCheck f birth A i (row x) = true := by exact hc 0 (by simp)
    obtain ⟨ha,hv⟩ := Bool.and_eq_true_iff.mp hx
    have he := red_oracle t _ h f (addS 1 (row x) [])
    rw [beq_iff_eq.mp ha,Option.map_some] at he
    have hc' (n : ℕ) (hn : n < xs.length) : rowCheck f birth A (i+1+n) (row xs[n]) = true := by
      have hh := hc (n+1) (by simp [hn])
      change rowCheck f birth A (i+(n+1)) (row xs[n]) = true at hh
      rwa [show i+1+n=i+(n+1) by omega]
    obtain ⟨u,hu,gu,su⟩ := ih (i+1) (commit t (A i)) (next_view birth A i t h hv) (sound_commit hg hv) hc'
    refine ⟨u,?_,gu,?_⟩
    · simpa only [List.map_cons,build,he,Option.bind_some] using hu
    · rw [su,size_commit h hv]; simp only [List.length_cons,List.range'_succ,List.countP_cons]; omega
/-- Independent checks of a static signed pivot certificate imply the literal original elimination result, with its precise input order and fuel. -/
theorem rank_from_rows {α : Type} (f : ℕ) (row : α → Row) (birth : ℕ → ℕ) (A : ℕ → Act) (xs : List α)
    (hc : ∀ i : Fin xs.length, rowCheck f birth A i.val (row xs[i.val]) = true) :
    rank? f (xs.map row) = some ((List.range xs.length).countP (fun n => (A n).isSome)) := by
  obtain ⟨u,hu,gu,su⟩ := build_rows f row birth A xs 0 ∅ (by simp [view]) (by intro k r hr; simp at hr) (by intro n hn; simpa only [Nat.zero_add] using hc ⟨n,hn⟩)
  have hg : good u = true := List.all_eq_true.mpr (fun k hk => gu k _ (Std.TreeMap.getElem?_eq_some_getElem! (Std.TreeMap.mem_keys.mp hk)))
  simp [rank?,hu,hg,su,List.range_eq_range']
end E6Sp4InstantonComplex.Q4Checkpoint
