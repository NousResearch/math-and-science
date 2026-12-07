import Lemmas.CenterAverage
import Lemmas.TransversalDelete
import Lemmas.SignedDensity
open scoped Classical

theorem icoTransversalProduct (G : IcoGraphs) (c : IcoCuts) (hf : ∀ n, icoFree (G n)) (hb : icoBalanced c) (he : icoCoarse G c) (K : ℕ) (ε : ℝ) (hε : 0 < ε) : icoEv (fun n => ∀ S : Finset (Fin n), S.card ≤ K → (∑ v ∈ S, icoMaskDensity (G n) (c n) ∅ v 0 * icoMaskDensity (G n) (c n) ∅ v 1 * icoMaskDensity (G n) (c n) ∅ v 2) ≤ 2+ε) := by
  let C := (K.choose 3:ℝ)+1
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := ε/(768*C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have cost : 768*C*δ=ε := by dsimp [δ]; field_simp
  obtain ⟨N₁,h₁⟩ := hb (1/12) (by norm_num)
  obtain ⟨N₂,h₂⟩ := he (δ^2/4) (by positivity)
  obtain ⟨N₃,h₃⟩ := exists_nat_gt (1/δ)
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn S hS
  have hn₁ : N₁ ≤ n := le_trans (le_max_left ..) hn
  have hn₂₃ : max N₂ N₃ ≤ n := le_trans (le_max_right ..) hn
  have hn₂ : N₂ ≤ n := le_trans (le_max_left ..) hn₂₃
  have hn₃ : (N₃:ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right ..) hn₂₃
  let D := δ*(n:ℝ)
  have hd : 1 < D := by simpa only [D,mul_comm δ] using (div_lt_iff₀ hδ).mp (h₃.trans_le hn₃)
  have hnpos : (0:ℝ) < n := pos_of_mul_pos_right (show 0 < D by linarith) hδ.le
  have edit : 4*(icoInt (G n) (c n) Finset.univ + icoHole (G n) (c n)) ≤ D^2 := by dsimp [D]; nlinarith only [h₂ n hn₂]
  obtain ⟨R,hr,hed⟩ := icoTransversalDelete (G n) (c n) D (by linarith) edit
  let H := R.card + (9*⌊D⌋₊+2)
  have hH : (H:ℝ) ≤ 12*D := by dsimp only [H]; push_cast; linarith [Nat.floor_le (show 0 ≤ D by linarith)]
  let P := icoPart (c n)
  let sz (i : Fin 3) := ((P i).card:ℝ)
  let N (v : Fin n) (i : Fin 3) := (((P i).filter ((G n).Adj v)).card:ℝ)
  let den := sz 0*sz 1*sz 2
  have low (i : Fin 3) : (n:ℝ)/4 ≤ sz i := by have q := (abs_le.mp (h₁ n hn₁ i)).1; dsimp [sz,P]; linarith
  have pos (i : Fin 3) : 0 < sz i := by linarith [low i]
  have dpos : 0 < den := mul_pos (mul_pos (pos _) (pos _)) (pos _)
  have dlow : (n:ℝ)^3 ≤ 64*den := by
    have H := mul_le_mul (mul_le_mul (low 0) (low 1) (by positivity) (pos _).le) (low 2) (by positivity) (mul_pos (pos _) (pos _)).le
    dsimp only [den]; nlinarith only [H]
  have av := icoCenterAverage (G n) (c n) S H (fun p _ => icoThreeCenterCap (G n) (c n) R D (hf n) hed p)
  have avg : (∑ v ∈ S, N v 0*N v 1*N v 2) ≤ 2*den + (S.card.choose 3:ℝ)*((H:ℝ)*(n:ℝ)^2) := by dsimp only [N,den,sz,P]; exact_mod_cast av
  let p := icoMaskDensity (G n) (c n) ∅
  have pval (v i) : p v i * sz i = N v i := by
    change icoMaskDensity _ _ _ _ _ * _ = _; simp only [icoMaskDensity, Finset.sdiff_empty]; exact div_mul_cancel₀ _ (pos _).ne'
  have conv (v : Fin n) : N v 0*N v 1*N v 2 = (p v 0*p v 1*p v 2)*den := by rw [←pval v 0,←pval v 1,←pval v 2]; dsimp [den]; ring
  simp_rw [conv,← Finset.sum_mul] at avg
  have ch : (S.card.choose 3:ℝ) ≤ C := by
    have q : (S.card.choose 3:ℝ) ≤ K.choose 3 := by exact_mod_cast Nat.choose_le_choose 3 hS
    dsimp only [C]; linarith
  have mix := mul_le_mul ch hH (by positivity : 0 ≤ (H:ℝ)) hC.le
  change (∑ v ∈ S, p v 0*p v 1*p v 2) ≤ _
  apply (mul_le_mul_iff_left₀ dpos).mp
  have eqq : C*(12*D)*(n:ℝ)^2 = ε*(n:ℝ)^3/64 := by dsimp only [D]; rw [←cost]; ring
  nlinarith only [avg,mul_le_mul_of_nonneg_right mix (sq_nonneg (n:ℝ)),eqq,mul_le_mul_of_nonneg_left dlow hε.le]
