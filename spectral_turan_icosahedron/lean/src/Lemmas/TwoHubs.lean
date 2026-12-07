import Lemmas.Saturation

open scoped Classical

/-- The signed row sum is internal degree minus missing cross degree. -/
private theorem icoHub_budget {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) :
    (∑ v, |icoU G c v|) ≤ 6 * (icoInt G c Finset.univ + icoHole G c) / n := by
  classical
  let I (v : Fin n) : ℝ := ((Finset.univ.filter (fun w => c w = c v ∧ G.Adj v w)).card : ℝ)
  let H (v : Fin n) : ℝ := ((Finset.univ.filter (fun w => c w ≠ c v ∧ ¬ G.Adj v w)).card : ℝ)
  have he (v : Fin n) : icoSigned G c v = I v - H v := by
    have hn : (n : ℝ) = ∑ _w : Fin n, (1 : ℝ) := by simp
    unfold icoSigned icoDeg icoPart I H
    rw [hn]
    simp only [← Finset.sum_boole, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : c w = c v <;> by_cases a : G.Adj v w <;> simp [h,a]
  have hh (v : Fin n) : |icoSigned G c v| ≤ I v + H v := by
    rw [he, abs_le]
    have hI : 0 ≤ I v := by dsimp [I]; positivity
    have hH : 0 ≤ H v := by dsimp [H]; positivity
    constructor <;> linarith
  calc
    _ = (3 * ∑ v, |icoSigned G c v|) / n := by
      simp only [icoU,abs_div,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3), abs_of_nonneg (show (0:ℝ) ≤ n by positivity),Finset.mul_sum,Finset.sum_div]
    _ ≤ (3 * ∑ v, (I v + H v)) / n := by
      gcongr
      exact hh _
    _ = _ := by rw [Finset.sum_add_distrib]; unfold icoInt icoHole I H; ring

/-- Quantitative version of the second-moment argument. Truncation below `t`
leaves at most `t*M` square mass and at most `M/t` remaining coordinates. -/
private theorem icoHub_extract {n K : ℕ} (j₀ : Fin n) (u : Fin n → ℝ)
    {M γ t : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) (ht : 0 < t)
    (ht' : t ≤ γ/16) (hMt : t*M ≤ γ/16) (hK : M/t ≤ (K : ℝ))
    (hL : (∑ i, |u i|) ≤ M) (hu : ∀ i, -t ≤ u i ∧ u i ≤ 1+t)
    (hcap : ∀ S : Finset (Fin n), S.card ≤ K → (∑ i ∈ S, u i) ≤ 2+t)
    (hmom : 2-t ≤ ∑ i, (u i)^2) : ∃ a b, a ≠ b ∧ 1-γ < u a ∧ 1-γ < u b := by
  classical
  let S := Finset.univ.filter (fun i => t < u i)
  have hS {i} (hi : i ∈ S) : t < u i := (Finset.mem_filter.mp hi).2
  have hcard : S.card ≤ K := by
    have hb : (S.card : ℝ)*t ≤ M := calc
      _ = ∑ _i ∈ S, t := by simp
      _ ≤ ∑ i ∈ S, |u i| := Finset.sum_le_sum fun i hi => (hS hi).le.trans (le_abs_self _)
      _ ≤ ∑ i, |u i| := Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
      _ ≤ M := hL
    exact_mod_cast ((le_div_iff₀ ht).mpr hb).trans hK
  have htail : (∑ i ∈ (Finset.univ \ S), (u i)^2) ≤ t*M := calc
    _ ≤ ∑ i ∈ (Finset.univ \ S), t*|u i| := by
      apply Finset.sum_le_sum
      intro i hi
      have hn : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hhi : u i ≤ t := by simpa [S] using hn
      have ha := abs_le.mpr ⟨(hu i).1, hhi⟩
      nlinarith [mul_nonneg (abs_nonneg (u i)) (sub_nonneg.mpr ha), sq_abs (u i)]
    _ ≤ t*(∑ i, |u i|) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun i => abs_nonneg (u i)) ht.le
    _ ≤ _ := by gcongr
  by_contra hf
  have hj : ∃ j, ∀ i, i ≠ j → u i ≤ 1-γ := by
    by_cases he : ∃ j, 1-γ < u j
    · obtain ⟨j,hj⟩ := he
      exact ⟨j, fun i hij => le_of_not_gt fun hi => hf ⟨i,j,hij,hi,hj⟩⟩
    · exact ⟨j₀, fun i _ => le_of_not_gt fun hi => he ⟨i,hi⟩⟩
  obtain ⟨j,hj⟩ := hj
  have hsat := icoSaturation S u j γ t hγ.le ht.le
    (fun i hi => ⟨(ht.trans (hS hi)).le,(hu i).2⟩) (fun i _ hij => hj i hij)
  have hsum := Finset.sum_sdiff (s₂ := Finset.univ) (f := fun i => (u i)^2) (Finset.subset_univ S)
  have hb := mul_le_mul_of_nonneg_left (hcap S hcard) (sub_nonneg.mpr hγ')
  have ht1 : t ≤ 1 := by linarith
  nlinarith [mul_nonneg ht.le (sub_nonneg.mpr ht1)]

theorem icoTwoHubs (G : IcoGraphs) (c : IcoCuts) (hb : icoBalanced c) (hl : icoLin G c) (hd : icoMinDeg G) (hc : icoCap G c) (hm : icoMoment G c) : icoHubs G := by
  classical
  intro ε hε
  obtain ⟨C,N₀,h₀⟩ := hl
  let γ : ℝ := min ε 1
  have hγ : 0 < γ := lt_min hε (by norm_num)
  have hγ' : γ ≤ 1 := min_le_right _ _
  have hγε : γ ≤ ε := min_le_left _ _
  let M : ℝ := max (6*C) 1
  have hM : 0 < M := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) (le_max_right _ _)
  have hMC : 6*C ≤ M := le_max_left _ _
  let t : ℝ := min (γ/16) ((γ/16)/M)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht' : t ≤ γ/16 := min_le_left _ _
  have hMt : t*M ≤ γ/16 := (le_div_iff₀ hM).mp (min_le_right _ _)
  obtain ⟨K,hK⟩ := exists_nat_gt (M/t)
  obtain ⟨N₁,h₁⟩ := hb (t/6) (by positivity)
  obtain ⟨N₂,h₂⟩ := hd (t/6) (by positivity)
  obtain ⟨N₃,h₃⟩ := hc K t ht
  obtain ⟨N₄,h₄⟩ := hm t ht
  refine ⟨N₀+N₁+N₂+N₃+N₄+1, fun n hn => ?_⟩
  have hn' : 0 < n := by omega
  have hnR : (0:ℝ) < n := by exact_mod_cast hn'
  have hlin := h₀ n (by omega)
  have hbal := h₁ n (by omega)
  have hdeg := h₂ n (by omega)
  have hcap := h₃ n (by omega)
  have hmom := h₄ n (by omega)
  have hL : (∑ v, |icoU (G n) (c n) v|) ≤ M := by
    refine (icoHub_budget (G n) (c n)).trans ?_
    apply (div_le_iff₀ hnR).mpr
    nlinarith only [hlin, mul_le_mul_of_nonneg_right hMC hnR.le]
  have hu (v : Fin n) : -t ≤ icoU (G n) (c n) v ∧ icoU (G n) (c n) v ≤ 1+t := by
    obtain ⟨hb₁,hb₂⟩ := abs_le.mp (hbal (c n v))
    have hmax : icoDeg (G n) v ≤ (n:ℝ) := by
      unfold icoDeg
      exact_mod_cast (Finset.card_le_univ _).trans (by simp)
    unfold icoU icoSigned
    constructor
    · apply (le_div_iff₀ hnR).mpr
      linarith only [hb₁, hdeg v]
    · apply (div_le_iff₀ hnR).mpr
      have htn := mul_nonneg ht.le hnR.le
      linarith only [hb₂,hmax,htn]
  obtain ⟨a,b,hab,ha,hb'⟩ := icoHub_extract ⟨0,hn'⟩ (icoU (G n) (c n)) hγ hγ' ht ht' hMt hK.le hL hu hcap hmom
  have hh (v : Fin n) (hv : 1-γ < icoU (G n) (c n) v) : (1-ε)*n ≤ icoDeg (G n) v := by
    unfold icoU icoSigned at hv
    have hv' := (lt_div_iff₀ hnR).mp hv
    have hb' := (abs_le.mp (hbal (c n v))).2
    have htε : γ/3+t/6 ≤ ε := by linarith only [hγε,ht',hγ]
    linarith only [hv',hb',mul_le_mul_of_nonneg_right htε hnR.le]
  exact ⟨a,b,hab,hh a ha,hh b hb'⟩
