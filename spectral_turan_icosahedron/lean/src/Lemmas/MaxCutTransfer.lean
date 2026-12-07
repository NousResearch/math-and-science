import Lemmas.CoarseScores
open scoped Classical
private theorem cutIdentity {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) : (∑ v, icoDeg G v) + 2*icoHole G c - 2*icoInt G c Finset.univ + (∑ i, (((icoPart c i).card:ℝ)-n/3)^2) = 2*(n:ℝ)^2/3 := by
  let s (i : Fin 3) := ((icoPart c i).card:ℝ)
  have hs : ∑ i, s i = n := by simpa [s,icoPart] using Finset.sum_fiberwise Finset.univ c (fun _ => (1:ℝ))
  have same : (∑ v, s (c v)) = ∑ i, (s i)^2 := by
    rw [← Finset.sum_fiberwise Finset.univ c (fun v => s (c v))]; apply Finset.sum_congr rfl; intro i _
    calc _ = ∑ _v ∈ icoPart c i, s i := Finset.sum_congr rfl fun v hv => congrArg s (Finset.mem_filter.mp hv).2
         _ = _ := by simp [s,pow_two]
  have H : (∑ v, icoDeg G v) + 2*icoHole G c - 2*icoInt G c Finset.univ + ∑ v, s (c v) = (n:ℝ)^2 := by
    unfold icoDeg icoHole icoInt; dsimp only [s,icoPart]; rw [show (n:ℝ)^2 = ∑ _i : Fin n, ∑ _j : Fin n, (1:ℝ) by simp [pow_two]]
    simp only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num),← Finset.sum_boole,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; by_cases eq : c j = c i <;> by_cases adj : G.Adj i j <;> norm_num [eq,adj]
  have bal : (∑ i, (s i - n/3)^2) = (∑ i, s i^2) - (n:ℝ)^2/3 := by
    simp_rw [show ∀ i, (s i - n/3)^2 = s i^2 - (2*(n:ℝ)/3)*s i + ((n:ℝ)/3)^2 by intro; ring, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]; simp; ring
  change _ + (∑ i, (s i - n/3)^2) = _; linarith only [H,same,bal]

set_option maxHeartbeats 1500000 in
theorem icoMaxCutTransfer (G : IcoGraphs) (hg : ∀ ε : ℝ, 0 < ε → icoEv (fun n => ∃ d : Fin n → Fin 3, icoInt (G n) d Finset.univ ≤ ε*(n:ℝ)^2 ∧ (2/3-ε)*(n:ℝ)^2 ≤ ∑ v, icoDeg (G n) v)) : ∃ c : IcoCuts, icoMaxCut G c ∧ icoBalanced c ∧ icoCoarse G c := by
  have pick (n : ℕ) : ∃ c : Fin n → Fin 3, ∀ d : Fin n → Fin 3, icoInt (G n) c Finset.univ ≤ icoInt (G n) d Finset.univ := by
    obtain ⟨c,_,hc⟩ := Finset.exists_min_image Finset.univ (fun d => icoInt (G n) d Finset.univ) ⟨fun _ => 0,Finset.mem_univ _⟩
    exact ⟨c,fun d => hc d (Finset.mem_univ _)⟩
  choose c hc using pick; refine ⟨c,hc,?_,?_⟩
  · intro ε he; obtain ⟨N,hN⟩ := hg (ε^2/3) (by positivity); refine ⟨N,fun n hn i => ?_⟩
    obtain ⟨d,hi,hd⟩ := hN n hn; have hI := (hc n d).trans hi
    have ht := cutIdentity (G n) (c n); have ho : 0 ≤ icoHole (G n) (c n) := by unfold icoHole; exact div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)
    have hs := Finset.single_le_sum (f:=fun i => (((icoPart (c n) i).card:ℝ)-n/3)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity); rw [sq_abs]; linarith only [ht,hI,hd,ho,hs]
  · intro ε he; obtain ⟨N,hN⟩ := hg (ε/3) (by positivity); refine ⟨N,fun n hn => ?_⟩
    obtain ⟨d,hi,hd⟩ := hN n hn; have hI := (hc n d).trans hi; have ht := cutIdentity (G n) (c n)
    have hpos := Finset.sum_nonneg (s:=Finset.univ) (fun (i : Fin 3) _ => sq_nonneg (((icoPart (c n) i).card:ℝ)-n/3))
    linarith only [ht,hI,hd,hpos,mul_nonneg he.le (sq_nonneg (n:ℝ))]
