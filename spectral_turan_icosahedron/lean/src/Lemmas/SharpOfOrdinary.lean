import Lemmas.FiniteCutoff
import Lemmas.EditAccounting
open scoped Classical

theorem icoSharpOfOrdinary (budget : ∀ (K : ℕ) (η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧ icoEv (fun n => ∀ (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (R U : Finset (Fin n)), icoFree G → U ⊆ R → U.card ≤ K → (R.card : ℝ) ≤ δ*n → (∀ i, |((icoPart c i).card : ℝ) - (n:ℝ)/3| ≤ δ*n) → (∀ v ∉ R, icoEdDeg G c v ≤ δ*n) → icoInt G c (Finset.univ \ R) + (∑ v ∈ U, icoSigned G c v) ≤ (2/3+η)*n)) (G : IcoGraphs) (c : IcoCuts) (hf : ∀ n, icoFree (G n)) (hb : icoBalanced c) (hl : icoLin G c) : icoSharp G c := by
  classical
  intro ε hε
  let η := ε/3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C,N,hN⟩ := hl
  choose δ hd hh using (fun k => budget k η hη)
  obtain ⟨M, hM⟩ := icoFiniteCutoff (2*C) η hη δ hd
  have localEv (k : ℕ) : icoEv (fun n => ∀ R U : Finset (Fin n), U ⊆ R → U.card ≤ k → R.card ≤ M → (∀ v ∉ R, icoEdDeg (G n) (c n) v ≤ δ k*n) → icoInt (G n) (c n) (Finset.univ \ R) + (∑ v ∈ U, icoSigned (G n) (c n) v) ≤ (2/3+η)*n) := by
    obtain ⟨N0,h0⟩ := hh k
    obtain ⟨N1,h1⟩ := hb (δ k) (hd k)
    obtain ⟨N2,h2⟩ := exists_nat_gt ((M:ℝ)/δ k)
    refine ⟨max N0 (max N1 N2),?_⟩
    intro n hn R U hu hk hr hw
    apply h0 n (by omega) _ _ _ _ (hf n) hu hk _ (h1 n (by omega)) hw
    have Hn : (N2:ℝ) ≤ n := by exact_mod_cast (show N2 ≤ n by omega)
    have HM : (M:ℝ) ≤ (n:ℝ)*δ k := (div_le_iff₀ (hd k)).mp (by linarith : (M:ℝ)/δ k ≤ n)
    have HR : (R.card:ℝ) ≤ M := by exact_mod_cast hr
    nlinarith
  choose Nk hNk using localEv
  let Ns := (Finset.range (M+1)).sup Nk
  obtain ⟨N2,h2⟩ := exists_nat_gt ((M:ℝ)^2/η)
  refine ⟨max 1 (max N (max Ns N2)),?_⟩
  intro n hn
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  let w (v : Fin n) := icoEdDeg (G n) (c n) v / n
  have wg (v) : 0 ≤ w v := by dsimp [w,icoEdDeg]; positivity
  have sumw : (∑ v, w v) ≤ 2*C := by
    dsimp [w]; rw [← Finset.sum_div, div_le_iff₀ hnR, (icoEditAccounting (G n) (c n) ∅ ∅ (by simp)).1]
    linarith [hN n (by omega)]
  obtain ⟨k,hk,U,R,hu,huc,hrc,hout,htail⟩ := hM n w wg sumw
  have hnK : Nk k ≤ n := le_trans (Finset.le_sup (f:=Nk) (Finset.mem_range.mpr (show k<M+1 by omega))) (show Ns ≤ n by omega)
  have main := hNk k n hnK R U hu huc hrc (fun v hv => (div_le_iff₀ hnR).mp (hout v hv))
  change (∑ v ∈ R\U, icoEdDeg (G n) (c n) v / n) ≤ η at htail
  rw [← Finset.sum_div, div_le_iff₀ hnR] at htail
  have hNr : (N2:ℝ) ≤ n := by exact_mod_cast (show N2 ≤ n by omega)
  have hsq : (M:ℝ)^2 ≤ (n:ℝ)*η := (div_le_iff₀ hη).mp (by linarith : (M:ℝ)^2/η ≤ n)
  have hr : (R.card:ℝ) ≤ M := by exact_mod_cast hrc
  have bound := (icoEditAccounting (G n) (c n) U R hu).2
  dsimp [η] at htail main hsq
  nlinarith only [bound, main,htail,hsq, sq_le_sq' (by linarith [Nat.cast_nonneg (α:=ℝ) R.card, Nat.cast_nonneg (α:=ℝ) M] : -(M:ℝ) ≤ R.card) hr]
