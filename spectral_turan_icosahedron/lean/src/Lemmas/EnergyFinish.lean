import Lemmas.SwitchMinDeg
open scoped Classical
noncomputable section

private theorem radAtMost {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (hp : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = n) (he : ∀ i, (∑ j, if G.Adj i j then x j else 0) = icoRad G*x i) : icoRad G ≤ n := by
  have p (i) : icoRad G*x i ≤ n := by rw [← he, ← hs]; apply Finset.sum_le_sum; intro j _; split_ifs <;> first | exact le_rfl | exact hp j
  have z := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => p i)
  rw [← Finset.mul_sum,hs] at z
  have w : icoRad G*(n:ℝ) ≤ n*n := by simpa using z
  exact le_of_mul_le_mul_right w (by exact_mod_cast hn)

private theorem holePos {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) : 0 ≤ icoHole G c := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by norm_num)

theorem icoEnergyFinish (G : IcoGraphs) (c : IcoCuts) (h : ∀ n, icoBest (G n)) (hb : icoBalanced c) (hc : icoCoarse G c) (hi : ∃ K : ℝ, icoEv (fun n => icoInt (G n) (c n) Finset.univ ≤ K*n)) : icoLin G c ∧ icoMinDeg G ∧ icoVariance G := by
  obtain ⟨K,I,hI⟩ := hi
  obtain ⟨A,hA⟩ := icoSwitchBoundsEventually G c h hb hc (1/6) (by norm_num)
  obtain ⟨B,hB⟩ := icoBestFloor G h
  let N := max 1 (max I (max A B))
  have main (n : ℕ) (hn : N ≤ n) : icoInt (G n) (c n) Finset.univ + icoHole (G n) (c n) ≤ 17*K*n ∧ ∃ x : Fin n → ℝ, (∀ v, 0 ≤ x v) ∧ (∑ v, x v) = n ∧ (∀ v, (∑ w, if (G n).Adj v w then x w else 0) = icoRad (G n)*x v) ∧ (∑ v, (x v-1)^2) ≤ 12*K := by
    dsimp [N] at hn
    have np : 0 < n := by omega
    obtain ⟨x,hp,hs,he⟩ := icoPerron np (G n)
    let r := icoRad (G n)
    let V := ∑ i, (x i-1)^2
    have hr := hB n (by omega)
    have nn : (0:ℝ) < n := by exact_mod_cast np
    have frac := hA n (by omega) x hp hs he
    have rr : r ≤ n := radAtMost np _ x hp hs he
    have hx (v : Fin n) : 1/2 ≤ x v ∧ x v ≤ 2 := by
      refine ⟨?_,icoPerronTwo np _ x hp hs he hr v⟩
      apply le_of_mul_le_mul_right _ nn; have z := (frac v).2; change _ ≤ r*x v at z; nlinarith only [z,mul_le_mul_of_nonneg_right rr (hp v)]
    have en := icoCutEnergyBounds (G n) (c n) x (1/2) r (by norm_num) hx hs he
    change (r-2*n/3)*n+r*V+_ ≤ _ at en
    have v0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have z0 := holePos (G n) (c n)
    have r0 : 0 ≤ r := by dsimp [r]; linarith only [hr,nn]
    have qi := hI n (by omega)
    change 2*(n:ℝ)/3 ≤ r at hr
    constructor
    · nlinarith only [qi,en,mul_nonneg (sub_nonneg.mpr hr) nn.le,mul_nonneg r0 v0]
    · refine ⟨x,hp,hs,he,?_⟩; change V ≤ 12*K; apply le_of_mul_le_mul_right _ nn; nlinarith only [en,qi,z0,mul_nonneg (sub_nonneg.mpr hr) nn.le,mul_le_mul_of_nonneg_right hr v0]
  exact ⟨⟨17*K,N,fun n hn => (main n hn).1⟩,icoSwitchMinDeg G c h hb hc,⟨12*K,N,fun n hn => (main n hn).2⟩⟩
