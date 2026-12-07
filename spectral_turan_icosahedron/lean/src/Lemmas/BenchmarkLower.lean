import Lemmas.FiniteRayleigh

open SpectralTuranIcosahedron
noncomputable section

/-- The two singleton hubs have tags 0,1. The ordinary vertices cycle through 2,3,4. -/
private def benchTag (i : ℕ) := if i < 2 then i else 2 + (i-2)%3

private theorem benchAdj {n} (i j : Fin n) :
    (extremalIcosa n).Adj i j ↔ benchTag i.val ≠ benchTag j.val := by
  change (i ≠ j ∧ (i.val < 2 ∨ j.val < 2 ∨ (i.val-2)%3 ≠ (j.val-2)%3)) ↔ _
  simp only [benchTag]; split_ifs <;> omega

private def benchFold (a b c : ℝ) (f : ℕ → ℝ) :=
  f 0 + f 1 + a * f 2 + b * f 3 + c * f 4

private theorem benchCycle (q r : ℕ) (hr : r < 3) :
    benchTag (3*q+2+r) = 2+r := by unfold benchTag; split_ifs <;> omega

private theorem benchFull (q : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (3*q+2), f (benchTag i) = benchFold q q q f := by
  induction q with
  | zero => norm_num [Finset.sum_range_succ, benchTag, benchFold]
  | succ q ih =>
    rw [show 3*(q+1)+2 = (3*q+2)+1+1+1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have h0 := benchCycle q 0 (by decide)
    simp only [Nat.add_zero] at h0
    rw [h0, benchCycle q 1 (by decide), show 3*q+2+1+1=3*q+2+2 by omega,
      benchCycle q 2 (by decide)]
    push_cast; simp only [benchFold]; ring

/-- Fold an arbitrary vertex sum by its five fibers, keeping the sharp rounding bound. -/
private theorem benchFibers (n : ℕ) (hn : 2 ≤ n) : ∃ a b c : ℝ,
    (∀ f : ℕ → ℝ, (∑ i : Fin n, f (benchTag i.val)) = benchFold a b c f) ∧
    a+b+c = (n:ℝ)-2 ∧ 3*(a^2+b^2+c^2) ≤ ((n:ℝ)-2)^2+2 := by
  let q := (n-2)/3
  have h0 := benchCycle q 0 (by decide)
  simp only [Nat.add_zero] at h0
  have cases' : n=3*q+2 ∨ n=3*q+2+1 ∨ n=3*q+2+1+1 := by dsimp [q]; omega
  rcases cases' with hn' | hn' | hn'
  · refine ⟨q,q,q,?_,?_,?_⟩
    · intro f; rw [Fin.sum_univ_eq_sum_range (fun i => f (benchTag i)), hn', benchFull]
    · rw [hn']; push_cast; ring
    · rw [hn']; push_cast; nlinarith
  · refine ⟨q+1,q,q,?_,?_,?_⟩
    · intro f; rw [Fin.sum_univ_eq_sum_range (fun i => f (benchTag i)), hn',
        Finset.sum_range_succ, benchFull, h0]; unfold benchFold; ring
    · rw [hn']; push_cast; ring
    · rw [hn']; push_cast; nlinarith
  · refine ⟨q+1,q+1,q,?_,?_,?_⟩
    · intro f; rw [Fin.sum_univ_eq_sum_range (fun i => f (benchTag i)), hn',
        Finset.sum_range_succ, Finset.sum_range_succ, benchFull, h0, benchCycle q 1 (by decide)]
      unfold benchFold; ring
    · rw [hn']; push_cast; ring
    · rw [hn']; push_cast; nlinarith

private def benchW (k : ℕ) : ℝ := if k < 2 then 3/2 else 1
private def benchEntry (i j : ℕ) : ℝ := if i ≠ j then benchW i * benchW j else 0

private theorem benchTrial (n : ℕ) (hn : 2 ≤ n) : ∃ x : Fin n → ℝ,
    normSq x = (n:ℝ)+5/2 ∧ ((2:ℝ)*n/3+5/3)*((n:ℝ)+5/2)-10 ≤ quadForm (extremalIcosa n) x := by
  classical
  obtain ⟨a,b,c,hf,hs,hsq⟩ := benchFibers n hn
  let x (i : Fin n) := benchW (benchTag i.val)
  refine ⟨x, ?_, ?_⟩
  · change (∑ i : Fin n, (benchW (benchTag i.val))^2) = _
    rw [hf (fun k => benchW k ^ 2)]
    norm_num [benchFold,benchW]; linarith
  · have hQ : quadForm (extremalIcosa n) x = benchFold a b c (fun k => benchFold a b c (benchEntry k)) := by
      unfold quadForm
      calc _ = ∑ i : Fin n, ∑ j : Fin n, benchEntry (benchTag i.val) (benchTag j.val) := by
             apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
             simp only [benchEntry,benchAdj,x]
           _ = _ := by
             simp_rw [hf (benchEntry _)]
             exact hf (fun k => benchFold a b c (benchEntry k))
    rw [hQ]; norm_num [benchFold,benchEntry,benchW]
    nlinarith [show (a+b+c)^2 = ((n:ℝ)-2)^2 by rw [hs]]

theorem icoBenchmarkLower : icoEv (fun n => (2 : ℝ)*n/3 + 5/3 - 10/((n:ℝ)+5/2) ≤ icoRad (SpectralTuranIcosahedron.extremalIcosa n)) := by
  refine ⟨2, fun n hn => ?_⟩
  obtain ⟨x,hD,hQ⟩ := benchTrial n hn
  have hpos : 0 < (n:ℝ)+5/2 := by positivity
  have hR := (icoFiniteRayleigh (by omega : 0 < n) (extremalIcosa n)).2 x
  rw [hD] at hR
  apply le_of_mul_le_mul_right _ hpos
  rw [sub_mul, div_mul_cancel₀ _ hpos.ne']
  exact hQ.trans hR
