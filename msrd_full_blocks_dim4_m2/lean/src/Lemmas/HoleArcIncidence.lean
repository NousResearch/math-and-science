import Lemmas.OddArcCompletion
open scoped Classical

theorem srHoleArcOfIncidence {F : Type} [Field F] (r : Fˣ) (x y : Fˣ → F) (R : Fˣ → Fˣ) (hr : ∀ u, R u = r*u^2) (f : Fˣ → F) (hf : ∀ i u, f u = x i*(u:F)+y i ↔ R u = i) (htri : ∀ u v w : Fˣ, R u ≠ R v → R v ≠ R w → R u ≠ R w → ∀ m n : F, f u=m*(u:F)+n → f v=m*(v:F)+n → f w≠m*(w:F)+n) : SRarc f := by
  intro u v w huv hvw huw H
  have hUV : (v:F)-(u:F) ≠ 0 := sub_ne_zero.mpr (fun h => huv (Units.ext h.symm))
  let m := (f v-f u)/((v:F)-(u:F)); let n := f u-m*(u:F)
  have hu : f u = m*(u:F)+n := by dsimp [n]; ring
  have hv : f v = m*(v:F)+n := by dsimp [n,m]; field_simp; ring
  have hw : f w = m*(w:F)+n := by dsimp [n,m]; field_simp; linear_combination -H
  have collapse (i j k : Fˣ) (hij : i ≠ j) (hR : R i = R j) (hi : f i=m*(i:F)+n) (hj : f j=m*(j:F)+n) (hk : f k=m*(k:F)+n) : R k = R i := by
    have H1 := ((hf (R i) i).2 rfl).symm.trans hi
    have H2 := ((hf (R i) j).2 hR.symm).symm.trans hj
    have hprod : (x (R i)-m)*((i:F)-(j:F))=0 := by linear_combination H1-H2
    have hx := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr fun h => hij (Units.ext h)))
    have hy : y (R i)=n := by rw [hx] at H1; exact add_left_cancel H1
    exact (hf (R i) k).mp (by rwa [hx,hy])
  have notall (h1 : R u=R v) (h2 : R u=R w) : False := by
    rw [hr,hr] at h1 h2
    have a1 := Units.sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel h1)
    have a2 := Units.sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel h2)
    exact hvw (neg_injective ((a1.resolve_left huv).symm.trans (a2.resolve_left huw)))
  by_cases h1 : R u=R v
  · exact notall h1 (collapse u v w huv h1 hu hv hw).symm
  by_cases h2 : R u=R w
  · exact h1 (collapse u w v huw h2 hu hw hv).symm
  by_cases h3 : R v=R w
  · exact h1 (collapse v w u hvw h3 hv hw hu)
  exact htri u v w h1 h3 h2 m n hu hv hw
