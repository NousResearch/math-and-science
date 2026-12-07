import Lemmas.OrdClassCases
open scoped Classical
noncomputable section

theorem icoOrdinaryBudget (K : ℕ) (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ icoEv (fun n => ∀ (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R U : Finset (Fin n)), icoFree G → U ⊆ R → U.card ≤ K → (R.card : ℝ) ≤ δ*n → (∀ i, |((icoPart c i).card : ℝ) - (n:ℝ)/3| ≤ δ*n) → (∀ v ∉ R, icoEdDeg G c v ≤ δ*n) → icoInt G c (Finset.univ \ R) + (∑ v ∈ U, icoSigned G c v) ≤ (2/3+ε)*n) := by
  let η := ε/3
  have hη : 0 < η := by dsimp [η]; positivity
  let k := (K:ℝ)
  let p := (2:ℝ)^K
  let C := (4*k+2)+144*k*p+3*(18+32/η)+k*(7+60*p)
  let B := 144*k*p+k*(2+16*p)
  have hC : 0 < C := by dsimp [C,k,p]; positivity
  let δ := min (1/192:ℝ) (η/C)
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hη hC)
  obtain ⟨N,hN⟩ := exists_nat_gt (B/η)
  refine ⟨δ,hδ,max N 192,?_⟩
  intro n hn G c R U hf hu hK hr hs hed
  let D := δ*(n:ℝ)
  have hn' : 192 ≤ (n:ℝ) := by exact_mod_cast (le_trans (le_max_right N 192) hn)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have small : D ≤ (1/192:ℝ)*n := mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)
  have big : 96*(D+1) ≤ n := by linarith
  have H := icoOrdClassCases G c R U hu D η hD hη hf hed hs hr big
  dsimp only at H
  have hk : (U.card:ℝ) ≤ k := by dsimp [k]; exact_mod_cast hK
  have hp : (2:ℝ)^U.card ≤ p := pow_le_pow_right₀ (by norm_num) hK
  apply le_trans H
  calc
    _ ≤ 2*(n:ℝ)/3+η*n+(4*k+2)*D+144*k*p*(D+1)+3*(18+32/η)*D+k*(2+7*D+4*p*(15*D+4)) := by gcongr
    _ = 2*(n:ℝ)/3+η*n+C*D+B := by dsimp only [C,B]; ring
    _ ≤ (2/3+ε)*n := by
      have dc : δ*C ≤ η := (le_div_iff₀ hC).mp (min_le_right ..)
      have H1 : C*D ≤ η*n := by dsimp only [D]; nlinarith only [mul_le_mul_of_nonneg_right dc (by positivity : 0 ≤ (n:ℝ))]
      have nN : (N:ℝ) ≤ n := by exact_mod_cast (le_trans (le_max_left N 192) hn)
      have H2 : B ≤ η*n := by have H4 := (div_lt_iff₀ hη).mp (hN.trans_le nN); linarith
      dsimp only [η] at H1 H2 ⊢; linarith only [H1,H2]
