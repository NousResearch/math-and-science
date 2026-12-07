import Lemmas.TransversalProduct
open scoped Classical

theorem icoTransversal (G : IcoGraphs) (c : IcoCuts) (hf : ∀ n, icoFree (G n)) (hb : icoBalanced c) (he : icoCoarse G c) : icoCap G c := by
  intro K ε hε
  let C := (K:ℝ)+1
  have hC : 0 < C := by dsimp [C]; positivity
  let δ := ε/(24*C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have cost : 24*C*δ=ε := by dsimp [δ]; field_simp
  obtain ⟨N₁,h₁⟩ := hb δ hδ
  obtain ⟨N₂,h₂⟩ := icoTransversalProduct G c hf hb he K (ε/2) (by positivity)
  refine ⟨max N₁ N₂+1, ?_⟩
  intro n hn S hS
  have hn₁ : N₁ ≤ n := by omega
  have hn₂ : N₂ ≤ n := by omega
  have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let p := icoMaskDensity (G n) (c n) ∅
  let prod (v : Fin n) := p v 0*p v 1*p v 2
  have pt (v : Fin n) : icoU (G n) (c n) v ≤ prod v + 12*δ := by
    have H := icoSignedDensityPoint (G n) (c n) ∅ v (δ*n) (by positivity) (fun i => by have h := (abs_le.mp (h₁ n hn₁ i)).2; linarith)
    simp only [Finset.card_empty,Nat.cast_zero,add_zero] at H
    change icoSigned (G n) (c n) v ≤ (n:ℝ)/3*prod v + 4*(δ*n) at H
    apply (div_le_iff₀ nn).mpr; linarith only [H]
  have avg : (∑ v ∈ S, prod v) ≤ 2+ε/2 := h₂ n hn₂ S hS
  have sz : (S.card:ℝ) ≤ C := by
    have q : (S.card:ℝ) ≤ K := by exact_mod_cast hS
    dsimp [C]; linarith
  have bound := Finset.sum_le_sum (s:=S) (fun v _ => pt v)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at bound
  nlinarith only [bound,avg,cost,mul_le_mul_of_nonneg_right sz hδ.le]
