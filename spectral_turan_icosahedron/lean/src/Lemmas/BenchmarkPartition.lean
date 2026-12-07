import Lemmas.IcoBase
open SpectralTuranIcosahedron
private def bcol {n : ℕ} (v : Fin n) : Fin 5 := ⟨if v.val < 2 then v.val else 2+(v.val-2)%3, by split <;> omega⟩
private theorem b_spec {n : ℕ} (u v : Fin n) : (extremalIcosa n).Adj u v ↔ bcol u ≠ bcol v := by
  change (u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ (u.val-2)%3 ≠ (v.val-2)%3)) ↔ _
  simp only [ne_eq, Fin.ext_iff, bcol]
  split_ifs <;> omega
private theorem b_card {n : ℕ} (hn : 2 ≤ n) (i : Fin 5) (hi : 2 ≤ i.val) : (icoPart (@bcol n) i).card = (n+2-i.val)/3 := by
  let M := (n+2-i.val)/3
  change (icoPart (@bcol n) i).card = M
  rw [← Finset.card_range M]
  apply Finset.card_bij (fun v _ => (v.val - 2)/3)
  · intro v hv
    have h : bcol v = i := (Finset.mem_filter.mp hv).2
    have hh := congrArg Fin.val h
    simp only [bcol] at hh
    split_ifs at hh <;> simp only [Finset.mem_range, M] <;> omega
  · intro u hu v hv he
    have h1 := congrArg Fin.val (Finset.mem_filter.mp hu).2
    have h2 := congrArg Fin.val (Finset.mem_filter.mp hv).2
    simp only [bcol] at h1 h2
    apply Fin.ext
    split_ifs at h1 h2 <;> omega
  · intro a ha
    have hav : a < M := Finset.mem_range.mp ha
    dsimp [M] at hav
    let v : Fin n := ⟨i.val + 3*a, by omega⟩
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · apply Fin.ext
      simp only [bcol, v]
      split_ifs <;> omega
    · dsimp [v]; omega

theorem icoBenchmarkPartition {n : ℕ} (hn : 2 ≤ n) : ∃ d : Fin n → Fin 5, (∀ u v, (extremalIcosa n).Adj u v ↔ d u ≠ d v) ∧ (∀ i : Fin 5, i.val < 2 → (icoPart d i).card = 1) ∧ ∃ q : ℕ, ∀ i : Fin 5, 2 ≤ i.val → (icoPart d i).card = q ∨ (icoPart d i).card = q+1 := by
  refine ⟨bcol, b_spec, ?_, (n-2)/3, ?_⟩
  · intro i hi
    let w : Fin n := ⟨i.val, by omega⟩
    suffices h : icoPart (@bcol n) i = {w} by simp [h]
    ext v
    simp only [icoPart, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, bcol, Fin.ext_iff, w]
    split_ifs <;> omega
  · intro i hi
    rw [b_card hn i hi]
    omega
