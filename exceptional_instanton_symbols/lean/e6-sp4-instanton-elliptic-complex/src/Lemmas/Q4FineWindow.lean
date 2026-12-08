import Lemmas.Q4FineSamples
namespace E6Sp4InstantonComplex.Q4Fine
set_option maxRecDepth 8192
set_option Elab.async false
def score (d : Bool) (k : ℕ) := (calcRank d (Fin.ofNat 512 k)).getD 100000
def window (d : Bool) (a l : ℕ) : ℕ := ((List.range' a l).map (score d)).sum
theorem window_add (d : Bool) (a m n : ℕ) : window d a (m+n) = window d a m + window d (a+m) n := by
  unfold window; rw [←List.range'_append (s:=a) (m:=m) (n:=n) (step:=1),List.map_append,List.sum_append,Nat.one_mul]
attribute [local irreducible] calcRank bucket color weight piece Q4Replay.fastRow q4Weights q4Matrix score window
private theorem window_all (d : Bool) : window d 0 512 = ∑ b : Fin 512, score d b.val := by
  rw [window,←List.range_eq_range',←List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_range]
private theorem opt_sound (x : Option ℕ) {n : ℕ} (h : x.getD 100000 ≤ n) (hn : n < 100000) : x = some (x.getD 100000) := by cases x <;> simp_all; omega
private theorem term_le {m : ℕ} (f : Fin m → ℕ) (b : Fin m) : f b ≤ ∑ j : Fin m, f j := Finset.single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
private theorem success (d : Bool) (b : Fin 512) (h : window d 0 512 < 100000) : calcRank d b = some (score d b.val) := by
  have hle := (term_le (fun j : Fin 512 => score d j.val) b).trans_eq (window_all d).symm
  simp only [score,Fin.ofNat_val_eq_self] at hle ⊢
  exact opt_sound _ hle h
theorem total_of_window (d : Bool) (N : ℕ) (hN : N < 100000) (hw : window d 0 512 = N) : (∑ w ∈ q4Weights, (q4Matrix d w).rank) = N := by
  have hh : window d 0 512 < 100000 := hw.trans_lt hN
  calc
    _ = ∑ b : Fin 512, score d b.val := (piece_sum color d).trans (Finset.sum_congr rfl fun b _ => rank_of_calc d b _ (success d b hh))
    _ = N := (window_all d).symm.trans hw
end E6Sp4InstantonComplex.Q4Fine
