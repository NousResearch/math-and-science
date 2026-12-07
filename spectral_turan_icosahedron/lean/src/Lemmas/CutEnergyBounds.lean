import Lemmas.WeightedCutIdentity
import Lemmas.Perron
import Lemmas.BenchmarkFree
import Lemmas.BenchmarkLower
open scoped Classical
noncomputable section

theorem icoBestFloor (G : IcoGraphs) (h : ∀ n, icoBest (G n)) : icoEv (fun n => 2*(n:ℝ)/3 ≤ icoRad (G n)) := by
  obtain ⟨N,hN⟩ := icoBenchmarkLower
  refine ⟨max N 8, fun n hn => ?_⟩
  have big : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  have inv : 10 / ((n:ℝ)+5/2) ≤ 5/3 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have b := hN n (by omega)
  have f := (h n).2 _ (icoBenchmarkFree n)
  linarith

theorem icoPerronTwo {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (hp : ∀ v, 0 ≤ x v) (hs : (∑ v, x v) = n) (he : ∀ v, (∑ w, if G.Adj v w then x w else 0) = icoRad G * x v) (hr : 2*(n:ℝ)/3 ≤ icoRad G) : ∀ v, x v ≤ 2 := by
  intro v
  have h : (∑ w, if G.Adj v w then x w else 0) ≤ ∑ w, x w := Finset.sum_le_sum fun w _ => by split_ifs <;> first | exact le_rfl | exact hp w
  rw [he,hs] at h
  have npos : (0:ℝ) < n := by exact_mod_cast hn
  by_contra! hbad
  nlinarith [mul_nonneg (sub_nonneg.mpr hr) (hp v), mul_pos npos (sub_pos.mpr hbad)]

theorem icoCutEnergyBounds {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (x : Fin n → ℝ) (a r : ℝ) (ha : 0 ≤ a) (hx : ∀ v, a ≤ x v ∧ x v ≤ 2) (hs : (∑ v, x v) = n) (he : ∀ v, (∑ w, if G.Adj v w then x w else 0) = r * x v) : (r - 2*n/3)*n + r*(∑ v, (x v-1)^2) + 2*a^2*icoHole G c ≤ 8*icoInt G c Finset.univ := by
  have id := icoWeightedCutIdentity G c x r hs he
  have hn := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg ((∑ v ∈ icoPart c i, x v) - n/3))
  have upper : (∑ v, ∑ w, if c w = c v ∧ G.Adj v w then x v*x w else 0) ≤ 8*icoInt G c Finset.univ := by
    unfold icoInt; simp only [← Finset.sum_boole]; rw [show (∀ t : ℝ, 8*(t/2) = 4*t) by intro; ring]; simp only [Finset.mul_sum,mul_ite,mul_zero,mul_one]; apply Finset.sum_le_sum; intro v _; apply Finset.sum_le_sum; intro w _; split_ifs
    · exact (mul_le_mul (hx v).2 (hx w).2 (ha.trans (hx w).1) (by norm_num : (0:ℝ) ≤ 2)).trans (by norm_num)
    · exact le_rfl
  have lower : 2*a^2*icoHole G c ≤ ∑ v, ∑ w, if c w ≠ c v ∧ ¬G.Adj v w then x v*x w else 0 := by
    unfold icoHole; simp only [← Finset.sum_boole]; rw [show (∀ t : ℝ, 2*a^2*(t/2) = a^2*t) by intro; ring]; simp only [Finset.mul_sum,mul_ite,mul_zero,mul_one]; apply Finset.sum_le_sum; intro v _; apply Finset.sum_le_sum; intro w _; split_ifs <;> first | exact le_rfl | simpa [pow_two] using mul_le_mul (hx v).1 (hx w).1 ha (ha.trans (hx v).1)
  linarith
