import Lemmas.SingleBudget
open scoped Classical

theorem icoFiniteTransversalBound {n K : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (S R : Finset (Fin n)) (hS : S.card ≤ K) (hSR : S ⊆ R) (D : ℝ) (hD : 1 ≤ D) (hf : icoFree G) (hed : ∀ v ∉ R, icoEdDeg G c v ≤ D) (hs : ∀ i, |((icoPart c i).card : ℝ) - (n:ℝ)/3| ≤ D) (hr : (R.card:ℝ) ≤ D) (hbig : 48*(D+1) ≤ n) : (∑ v ∈ S, icoSigned G c v) ≤ (2:ℝ)*n/3 + (2+(K:ℝ)*(9+76*(2:ℝ)^K))*D := by
  have HD : 0 ≤ D := by linarith
  have q := icoSingleBudget G c R S hSR 0 1 2 (by decide) (by decide) (by decide) D HD hf hed hs hr hbig
  have hp : 0 ≤ icoInt G c (icoPart c 0 \ R) := by unfold icoInt; positivity
  have step : 2+7*D+4*(2:ℝ)^S.card*(15*D+4) ≤ (9+76*(2:ℝ)^K)*D := by
    have H : (2:ℝ)^S.card ≤ (2:ℝ)^K := by gcongr; norm_num
    have fac : 0 ≤ 15*D+4 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right H fac,mul_nonneg (show 0 ≤ (2:ℝ)^K by positivity) (sub_nonneg.mpr hD),hD]
  have sk : (S.card:ℝ) ≤ K := by exact_mod_cast hS
  have sr := mul_le_mul step sk (by positivity : 0 ≤ (S.card:ℝ)) (by positivity : 0 ≤ (9+76*(2:ℝ)^K)*D)
  linarith only [q,hp,show (2+7*D+4*(2:ℝ)^S.card*(15*D+4))*(S.card:ℝ) ≤ ((9+76*(2:ℝ)^K)*D)*K from sr]
