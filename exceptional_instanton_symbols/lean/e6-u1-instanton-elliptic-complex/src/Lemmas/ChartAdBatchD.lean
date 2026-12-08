import Lemmas.ChartAdWords
namespace E6InstantonComplex.ChartAd
set_option maxHeartbeats 60000000
set_option maxRecDepth 8000
theorem batchD : ∀ t : Fin 4, ∀ k : TFLabel, checkB (Fin.ofNat 27 (23+t.val)) k = true := by intro t; fin_cases t <;> (intro k; cases k with | inl n => revert n; decide +kernel | inr n => revert n; decide +kernel)
end E6InstantonComplex.ChartAd
