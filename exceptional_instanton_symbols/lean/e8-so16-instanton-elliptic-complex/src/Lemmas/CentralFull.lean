import Lemmas.CentralBandOne
import Lemmas.CentralBandTwo
import Lemmas.CentralBandThree
namespace E8So16InstantonComplex
open Central
private lemma completeBand (i : ℕ) (h : i < 4) : band i = true := by interval_cases i; exacts [band_zero, band_one, band_two, band_three]
private lemma fromBand (i j : ℕ) (h : band i = true) (hj : j < 32) : search36 frozen (Fin.ofNat 128 (32*i+j)) = true := List.all_eq_true.mp h j (List.mem_range.mpr hj)
lemma central_sector_values (c : A) : Module.finrank ℂ (Sector c) = pred c := by
  apply search_ok; rw [freeze_ok]
  have he : Fin.ofNat 128 (32*(c.val/32)+c.val%32) = c := by apply Fin.ext; simp [Nat.div_add_mod]
  exact he ▸ fromBand (c.val/32) (c.val%32) (completeBand _ (by have := c.isLt; omega)) (Nat.mod_lt _ (by decide))
theorem central_full : qRank false (fun _ => 2) = 2100 := fourier_rank.trans ((Finset.sum_congr rfl fun c _ => central_sector_values c).trans pred_total)
end E8So16InstantonComplex
