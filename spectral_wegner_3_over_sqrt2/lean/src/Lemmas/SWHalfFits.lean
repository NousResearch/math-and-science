import Lemmas.SWBase

private theorem halfCd {x y c : ℕ} (hy : 0 < y) (h : x ≤ c*y) : swCd x y ≤ c := by
  unfold swCd
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hy).2
  rw [Nat.succ_mul]
  omega

-- A block count at least d gives a correction at most t when a-1 ≤ d*t.
private theorem halfF (v a d t : ℕ) (ha : 0 < a) (hd : 0 < d) (hv : d*a ≤ v) (ht : a ≤ d*t+1) : swF v a ≤ a+t := by
  have hq : d ≤ v/a := (Nat.le_div_iff_mul_le ha).2 hv
  have hrem := Nat.lt_div_mul_add (a := v) ha
  have hmul := Nat.mul_le_mul_right t hq
  apply halfCd (by omega : 0 < v/a)
  rw [Nat.add_mul, Nat.mul_comm a (v/a), Nat.mul_comm t (v/a)]
  omega

private theorem halfSlots (k n T : ℕ) (hn : 2*k+2 ≤ n) (hT : 1 ≤ T) (hTk : 2*T < k) :
    n*(T+1) ≤ (n/2)*(2*T+4) ∧ 1 ≤ swA n k T (n/2) ∧ swA n k T (n/2) ≤ (k+1)/2 := by
  have hp : 2*(n/2) ≤ n := by omega
  have hn' : 0 < n := by omega
  have hsub : k-2*T ≤ 2*((k+1)/2-T) := by omega
  have hnum : n/2*(k-2*T) ≤ ((k+1)/2-T)*n := calc
    _ ≤ (n/2)*(2*((k+1)/2-T)) := Nat.mul_le_mul_left _ hsub
    _ = ((k+1)/2-T)*(2*(n/2)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hp
  have hc := halfCd hn' hnum
  simp only [swA, ite_eq_left hp]
  refine ⟨?_, by omega, by omega⟩
  have he := Nat.mul_le_mul_right (T+1) (show n ≤ 2*(n/2)+1 by omega)
  have hs : T+1 ≤ 2*(n/2) := by omega
  nlinarith only [he, hs]

private theorem halfPlain (k B : ℕ) (hb : 1 ≤ B ∧ B ≤ 4) : 2*k+1 ≤ swW k B := by
  obtain ⟨h₁,h₂⟩ := hb
  interval_cases B <;> simp [swW, swPairs, le_max_iff]

private theorem halfPair (k g : ℕ) (hk : 5 ≤ k) (hg : 1 ≤ g ∧ g ≤ 7) : 2*k-3+(2*k-3)/7 ≤ swPairCap k 1 g := by
  let N := 2*k+1-4*1
  have hN : N = 2*k-3 := by dsimp [N]; omega
  have hq : 1 ≤ N / g := (Nat.le_div_iff_mul_le (by omega)).2 (by dsimp [N]; omega)
  have hN3 : 3 ≤ N := by dsimp [N]; omega
  have hdiv := Nat.div_le_div_left (a := N) hg.2 hg.1
  unfold swPairCap
  apply le_trans _ (le_max_left _ _)
  change _ ≤ (if 3 ≤ N ∧ 1 ≤ N/g then N+1*(N/g) else 0)
  rw [ite_eq_left ⟨hN3,hq⟩, one_mul, ← hN]
  omega

private theorem halfTier (k B : ℕ) (hk : 5 ≤ k) (hb : 2 ≤ B ∧ B ≤ 4) : 2*k-3+(2*k-3)/7 ≤ swW k B := by
  obtain ⟨h₁,h₂⟩ := hb
  interval_cases B <;> simp [swW, swPairs, le_max_iff]
  · exact Or.inr (halfPair k 7 hk (by decide))
  · exact Or.inr (Or.inl (halfPair k 6 hk (by decide)))
  · exact Or.inr (Or.inl (halfPair k 5 hk (by decide)))

theorem swHalfFits (k n B : ℕ) (hk : 5 ≤ k) (hn : 2*k+2 ≤ n) (hb : 1 ≤ B ∧ B ≤ 4) (hcase : 6*(k+1) ≤ n ∨ (500 ≤ k ∧ 2 ≤ B)) : swFits n k B (n/2) := by
  have hT : 1 ≤ swT k B ∧ 2*swT k B < k := by unfold swT; split <;> omega
  let a := swA n k (swT k B) (n/2)
  obtain ⟨hden, ha₀, ha₁⟩ := halfSlots k n (swT k B) hn hT.1 hT.2
  change 1 ≤ a at ha₀
  change a ≤ (k+1)/2 at ha₁
  refine ⟨hden, by omega, ha₀, by change a ≤ n/2; omega, ?_⟩
  change swF n (k+1) + swF (n/2) a ≤ swW k B
  rcases hcase with hlong | ⟨hbig, htier⟩
  · have h₁ := halfF n (k+1) 6 ((k+1+4)/6) (by omega) (by decide) hlong (by omega)
    have h₂ := halfF (n/2) a 6 ((a+4)/6) ha₀ (by decide) (by omega) (by omega)
    apply le_trans (add_le_add h₁ h₂)
    apply le_trans _ (halfPlain k B hb)
    by_cases h : k ≤ 10
    · interval_cases k <;> omega
    · omega
  · have h₁ := halfF n (k+1) 2 ((k+1)/2) (by omega) (by decide) (by omega) (by omega)
    have h₂ := halfF (n/2) a 2 (a/2) ha₀ (by decide) (by omega) (by omega)
    apply le_trans (add_le_add h₁ h₂)
    apply le_trans _ (halfTier k B hk ⟨htier, hb.2⟩)
    omega
