import Lemmas.SplitModel
namespace E8So16InstantonComplex
private theorem orbitCanon_len : canon64.length = 64 := by decide +kernel
private theorem orbitCanon_bound (i : Fin 128) : canonical i < 128 := by
  have h : i.val % 64 < canon64.length := by rw [orbitCanon_len]; omega
  unfold canonical maskOf
  rw [List.getD_eq_getElem _ _ h]
  exact List.mem_range.mp (List.mem_filter.mp (List.getElem_mem h)).1
private theorem orbitCanon_inj (i j : Fin 128) (h : canonical i = canonical j) : i.val % 64 = j.val % 64 := by
  have hi : i.val % 64 < canon64.length := by rw [orbitCanon_len]; omega
  have hj : j.val % 64 < canon64.length := by rw [orbitCanon_len]; omega
  have hn : canon64.Nodup := List.nodup_range.filter _
  unfold canonical maskOf at h
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact hn.getElem_inj_iff.mp h
private theorem orbitComplement : ∀ n : Fin 128, ((n:ℕ) ^^^ 255) = 255 - n.val := by decide +kernel
private theorem orbitSplit_eq (i : Fin 128) : splitMask i = (if i.val < 64 then canonical i else 255 - canonical i) := by
  unfold splitMask
  split <;> first | rfl | exact orbitComplement ⟨_,orbitCanon_bound i⟩
private theorem orbitSplit_bound (i : Fin 128) : splitMask i < 256 := by
  rw [orbitSplit_eq]; split <;> have := orbitCanon_bound i <;> omega
private theorem orbitSplit_inj : Function.Injective splitMask := by
  intro i j h
  rw [orbitSplit_eq, orbitSplit_eq] at h
  have hi := orbitCanon_bound i
  have hj := orbitCanon_bound j
  split_ifs at h <;> apply Fin.ext
  all_goals first | omega | have hh := orbitCanon_inj i j (by omega); omega
private theorem orbitPop_zero : ∀ n : Fin 256, pop8 n = 0 ↔ (n:ℕ) = 0 := by decide +kernel
theorem orbit_distance_zero_iff (i m : Fin 128) : pop8 (splitMask i ^^^ splitMask m) = 0 ↔ i = m := by
  have h : splitMask i ^^^ splitMask m < 2 ^ 8 := Nat.xor_lt_two_pow (orbitSplit_bound i) (orbitSplit_bound m)
  exact (orbitPop_zero ⟨_,h⟩).trans (Nat.xor_eq_zero_iff.trans orbitSplit_inj.eq_iff)
end E8So16InstantonComplex
