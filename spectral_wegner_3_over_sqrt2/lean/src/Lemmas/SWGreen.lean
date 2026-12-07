import Lemmas.SWGreenTooth
import Lemmas.SWGreenCycle
import Lemmas.SWGreenModel

theorem swGreen {n L : ℕ} {G : SimpleGraph (Fin n)} {h : Fin L → ℕ} (M : SWModel G L h) (hs : SpectralWegner3Sqrt2.SpectralRadiusLe G (3/Real.sqrt 2)) (x : Fin L → ℝ) (hx : ∀ i, h i = 0 → x i = 0) : (∑ i, ∑ j, swKernel L i.val j.val * x i * x j) ≤ ∑ i, (1+1/(swAmp (h i) : ℝ)) * (x i)^2 := by
  classical
  let q : ℝ := 1/Real.sqrt 2
  let y (i : Fin L) := ∑ j : Fin L, swKernel L i.val j.val * x j
  have hy (i : Fin L) : 3/Real.sqrt 2*y i - y ((finRotate L) i) - y ((finRotate L).symm i) = q*x i := by
    dsimp only [y]; rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    calc
      _ = ∑ j : Fin L, ((if i=j then q else 0) * x j) := by
        apply Finset.sum_congr rfl; intro j _
        rw [← swGreenCycle M.three i j]; ring
      _ = _ := by simp [ite_mul]
  choose f hf hE using fun i => swGreenTooth (h i) (x i) (y i) (hx i)
  have hp := swGreenModel M _ hs f
  simp_rw [hE,hf,hy] at hp
  have hq : 0 < q := by dsimp [q]; positivity
  apply le_of_sub_nonneg
  apply nonneg_of_mul_nonneg_right (a := q) _ hq
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  convert hp using 1
  apply Finset.sum_congr rfl; intro i _
  have ee : (∑ j : Fin L, swKernel L i.val j.val*x i*x j) = y i*x i := by
    rw [show y i*x i = ∑ j : Fin L, swKernel L i.val j.val*x j*x i by simp [y,Finset.sum_mul]]
    apply Finset.sum_congr rfl; intros; ring
  rw [ee]; change _ = _ + q*_; ring
