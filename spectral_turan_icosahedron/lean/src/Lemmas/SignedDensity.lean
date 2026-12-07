import Lemmas.ProbProduct
open scoped Classical
noncomputable section

def icoMaskDensity {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) (v : Fin n) (i : Fin 3) : ℝ := let P := icoPart c i \ R; ((P.filter (fun w => G.Adj v w)).card : ℝ) / P.card

theorem icoSignedDensityPoint {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R : Finset (Fin n)) (v : Fin n) (D : ℝ) (hD : 0 ≤ D) (hbal : ∀ i, ((icoPart c i).card : ℝ) ≤ (n:ℝ)/3 + D) : icoSigned G c v ≤ (n:ℝ)/3 * (icoMaskDensity G c R v 0 * icoMaskDensity G c R v 1 * icoMaskDensity G c R v 2) + R.card + 4*D := by
  let P (i : Fin 3) := icoPart c i \ R
  let N := Finset.univ.filter (fun w => G.Adj v w)
  let M := N \ R
  let p := icoMaskDensity G c R v
  have eqcard (i : Fin 3) : M.filter (fun w => c w = i) = (P i).filter (fun w => G.Adj v w) := by ext w; simp [M,N,P,icoPart]; tauto
  have hfib : M.card = ∑ i, ((P i).filter (fun w => G.Adj v w)).card := by
    simpa only [eqcard] using (Finset.card_eq_sum_card_fiberwise (s:=M) (t:=Finset.univ) (f:=c) (fun w _ => Finset.mem_univ _))
  have hdeg : icoDeg G v ≤ R.card + ∑ i, (((P i).filter (fun w => G.Adj v w)).card : ℝ) := by
    change (N.card : ℝ) ≤ _
    have h : N.card ≤ R.card + ∑ i, ((P i).filter (fun w => G.Adj v w)).card := by
      rw [←hfib, Nat.add_comm]
      exact Finset.card_le_card_sdiff_add_card
    exact_mod_cast h
  have hloc (i : Fin 3) : p i ∈ Set.Icc (0:ℝ) 1 ∧ (((P i).filter (fun w => G.Adj v w)).card : ℝ) ≤ (n:ℝ)/3*p i + D := by
    have hl := Finset.card_filter_le (P i) (fun w => G.Adj v w)
    have hu : ((P i).card : ℝ) ≤ (n:ℝ)/3 + D := (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset : P i ⊆ icoPart c i) : ((P i).card : ℝ) ≤ (icoPart c i).card) |>.trans (hbal i)
    by_cases hz : (P i).card = 0
    · have hzero : ((P i).filter (fun w => G.Adj v w)).card = 0 := by omega
      simpa [p,icoMaskDensity,←show icoPart c i \ R = P i from rfl,hz,hzero,P] using hD
    · have hp : (0:ℝ) < (P i).card := by exact_mod_cast Nat.pos_of_ne_zero hz
      have hden : p i = (((P i).filter (fun w => G.Adj v w)).card : ℝ) / (P i).card := rfl
      have hlo : 0 ≤ p i := by rw [hden]; positivity
      have hhi : p i ≤ 1 := by rw [hden,div_le_iff₀ hp,one_mul]; exact_mod_cast hl
      refine ⟨⟨hlo,hhi⟩, ?_⟩
      have hr : p i*(P i).card = (((P i).filter (fun w => G.Adj v w)).card : ℝ) := by rw [hden,div_mul_cancel₀ _ (ne_of_gt hp)]
      nlinarith only [hr,mul_nonneg (sub_nonneg.mpr hu) hlo,mul_nonneg hD (sub_nonneg.mpr hhi)]
  have hprod := icoProbProduct (hloc 0).1 (hloc 1).1 (hloc 2).1
  have hh := hbal (c v)
  rw [Fin.sum_univ_three] at hdeg
  change icoDeg G v - ((n:ℝ) - (icoPart c (c v)).card) ≤ (n:ℝ)/3*(p 0*p 1*p 2)+R.card+4*D
  nlinarith only [hdeg,hh,(hloc 0).2,(hloc 1).2,(hloc 2).2,mul_nonneg (show (0:ℝ) ≤ n by positivity) (sub_nonneg.mpr hprod)]
