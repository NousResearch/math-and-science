import Lemmas.SwitchDegreeFinite
open scoped Classical
noncomputable section

theorem icoSwitchBoundsEventually (G : IcoGraphs) (c : IcoCuts) (h : ∀ n, icoBest (G n)) (hb : icoBalanced c) (hc : icoCoarse G c) (ε : ℝ) (hε : 0 < ε) : icoEv (fun n => ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = n → (∀ i, (∑ j, if (G n).Adj i j then x j else 0) = icoRad (G n)*x i) → ∀ v, (2/3-ε)*n ≤ icoDeg (G n) v ∧ (2/3-ε)*n ≤ icoRad (G n)*x v) := by
  let η := min (ε/20) (1/12)
  have ηp : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨A,a⟩ := hb η ηp
  obtain ⟨B,b⟩ := hc (η^2/12) (by positivity)
  obtain ⟨C,c'⟩ := icoBestFloor G h
  refine ⟨max 200 (max A (max B C)), fun n hn x hp hs he v => ?_⟩
  have f := icoSwitchDegreeFinite (G n) (c n) x (h n) (by omega) η ηp (a n (by omega)) (min_le_right _ _) (b n (by omega)) hp hs he (c' n (by omega)) v
  have small : 20*η ≤ ε := by dsimp [η]; linarith [min_le_left (ε/20) (1/12)]
  have le : (2/3-ε)*n ≤ (2/3-20*η)*n := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact ⟨le.trans f.1,le.trans f.2⟩

theorem icoSwitchMinDeg (G : IcoGraphs) (c : IcoCuts) (h : ∀ n, icoBest (G n)) (hb : icoBalanced c) (hc : icoCoarse G c) : icoMinDeg G := by
  intro ε hε
  obtain ⟨A,a⟩ := icoSwitchBoundsEventually G c h hb hc ε hε
  refine ⟨max A 1, fun n hn v => ?_⟩
  obtain ⟨x,hp,hs,he⟩ := icoPerron (by omega : 0 < n) (G n)
  exact (a n (by omega) x hp hs he v).1
