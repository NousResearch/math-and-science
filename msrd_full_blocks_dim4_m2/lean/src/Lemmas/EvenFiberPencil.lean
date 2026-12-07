import Mathlib
open Finset

theorem srEvenFiberPencil {F I : Type} [Field F] [Fintype F] [Fintype I] [CharP F 2] [DecidableEq F] (g : I → F) (odd : Odd (Fintype.card I)) (small : ∀ c : F, (Finset.univ.filter (fun i : I => g i = c)).card ≤ 2) : let T := fun c : F => if (Finset.univ.filter (fun i : I => g i = c)).card = 1 then 1 else (0 : ℕ); 3 ≤ (∑ c : F, T c) + 2 * T (∑ i : I, g i) := by
  classical
  let N := fun c => (univ.filter (fun i : I => g i = c)).card
  let S := univ.filter (fun c => N c = 1)
  let D := univ.filter (fun c => N c = 2)
  have mass : (∑ c, N c) = Fintype.card I := by
    simpa [N] using (sum_fiberwise (univ : Finset I) g (fun _ => (1 : ℕ)))
  have hd (c : F) : N c = (if N c = 1 then 1 else 0) + 2 * (if N c = 2 then 1 else 0) := by
    have hl : N c ≤ 2 := small c
    split_ifs <;> omega
  have hm : S.card + 2 * D.card = Fintype.card I := by
    simpa only [sum_add_distrib, ← mul_sum, sum_boole, Nat.cast_id, S, D] using (calc
      (∑ c : F, ((if N c = 1 then 1 else 0) + 2 * (if N c = 2 then 1 else 0))) = ∑ c, N c := sum_congr rfl fun c _ => (hd c).symm
      _ = Fintype.card I := mass)
  change 3 ≤ (∑ c, if N c = 1 then 1 else (0:ℕ)) + 2 * (if N (∑ i, g i) = 1 then 1 else 0)
  rw [sum_boole]; change 3 ≤ S.card + _
  by_cases h : 3 ≤ S.card
  · omega
  have hs : S.card = 1 := by obtain ⟨k,hk⟩ := odd; omega
  obtain ⟨b,hb⟩ := card_eq_one.mp hs
  have h2 : (2:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
  have hf (c : F) : N c • c = if N c = 1 then c else 0 := by
    have hl : N c ≤ 2 := small c
    by_cases h1 : N c = 1
    · simp [h1]
    · have h02 : N c = 0 ∨ N c = 2 := by omega
      rcases h02 with h0 | h0 <;> simp [h0, nsmul_eq_mul, h2]
  have hfib := sum_fiberwise_eq_sum_filter' (univ : Finset I) (univ : Finset F) g id
  have hh : (∑ i, g i) = ∑ c : F, N c • c := by simpa [N] using hfib.symm
  have bs : (∑ i, g i) = b := by
    rw [hh]; simp_rw [hf]; rw [← sum_filter]; change (∑ c ∈ S, c) = b; simp [hb]
  have hbm : b ∈ S := by simp [hb]
  have hnb : N b = 1 := (mem_filter.mp hbm).2
  simp [bs,hnb,hs]
