import Lemmas.LambertLaurentQuotient
import Lemmas.LambertAnnularRigidity
open PowerSeries
namespace V7.Lambert
theorem discZeroOfOverlap (hs : ∀ i j:ℕ, (laurQuot j).coeff ((i:ℤ)-j)=(laurQuot i).coeff ((j:ℤ)-i)) (hb : ∀ n k:ℕ, n<k → (laurQuot n).coeff (-(k:ℤ))=0) : disc (1/12:ℂ)=0 := by
  have h (n:ℕ) : laurQuot n = 0 := annularRigidity _ laurQuot_invert hs hb laurQuot_normal n
  have H : laurNum=0 := by apply PowerSeries.ext; intro n; rw [laurQuot_spec,h,mul_zero,map_zero]
  have t := laurNum_expansion.symm
  rw [H,map_zero] at t
  apply PowerSeries.ext; intro m; apply PowerSeries.ext; intro n
  rw [← coefTr, t]; simp
end V7.Lambert
