import Lemmas.CompleteSquare
import Lemmas.BenchmarkLower
import Lemmas.BenchmarkFree
import Lemmas.MomentCutQuadratic
import Lemmas.MomentEditTaylor
open scoped Classical
open SpectralTuranIcosahedron

private theorem eigQ {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → ℝ) (hs : (∑ i, x i) = n) (he : ∀ i, (∑ j, if G.Adj i j then x j else 0) = icoRad G * x i) : quadForm G x = icoRad G*((n:ℝ) + ∑ i, (x i - 1)^2) := by
  have norm : (∑ i, x i^2) = (n:ℝ) + ∑ i, (x i - 1)^2 := by
    have point (i : Fin n) : (x i - 1)^2 = x i^2 - 2*x i + 1 := by ring
    simp_rw [point]; simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]; ring
  rw [← norm, Finset.mul_sum]; unfold quadForm; apply Finset.sum_congr rfl; intro i _
  calc _ = x i * ∑ j, if G.Adj i j then x j else 0 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
       _ = _ := by rw [he]; ring

private theorem momCross {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (x : Fin n → ℝ) (hn : 0 < (n:ℝ)) : 2*(∑ i, icoSigned G c i * (x i - 1)) ≤ 2*(n:ℝ)/3*(∑ i, (x i-1)^2) + (n:ℝ)/6*(∑ i, (icoU G c i)^2) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  have ha : 0 < 2*(n:ℝ)/3 := by positivity
  have h1 := icoCompleteSquare (b:=icoSigned G c i) (t:=x i - 1) ha
  have h2 : (icoSigned G c i)^2 / (2*(n:ℝ)/3) = (n:ℝ)/6*(icoU G c i)^2 := by unfold icoU; field_simp; ring
  rw [h2] at h1; linarith

theorem icoMomentLower (G : IcoGraphs) (c : IcoCuts) (h : ∀ n, icoBest (G n)) (hb : icoBalanced c) (hl : icoLin G c) (hv : icoVariance G) (hs : icoSharp G c) : icoMoment G c := by
  intro ε hε
  let δ : ℝ := min (ε/36) 1
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ ≤ ε/36 := min_le_left _ _
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨C,Nc,hc⟩ := hl
  obtain ⟨K,Nk,hk⟩ := hv
  obtain ⟨Ns,hS⟩ := hs δ hδ
  obtain ⟨Nb,hB⟩ := icoBenchmarkLower
  let t := δ / (|C| + 1)
  have ht : 0 < t := by dsimp [t]; positivity
  have htC : t*C ≤ δ := by
    have h' : t * (|C|+1) = δ := div_mul_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (show C ≤ |C|+1 by linarith [le_abs_self C]) ht.le).trans h'.le
  obtain ⟨Nm,hm⟩ := exists_nat_gt ((10 + K^2/(2*t))/δ)
  refine ⟨max (max (max Nc Nk) (max Ns Nb)) (max Nm 1), fun n hn => ?_⟩
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hNm : (Nm:ℝ) ≤ n := by exact_mod_cast (show Nm ≤ n by omega)
  have hbig := (div_lt_iff₀ hδ).1 (hm.trans_le hNm)
  have hK0 : 0 ≤ K^2/(2*t) := by positivity
  have hr : 10 / ((n:ℝ)+5/2) ≤ δ := by
    apply (div_le_iff₀ (by positivity)).2; nlinarith
  obtain ⟨x, _, hx, he, hvx⟩ := hk n (by omega)
  let V := ∑ i, (x i - 1)^2
  have v0 : 0 ≤ V := Finset.sum_nonneg fun i _ => sq_nonneg _
  have vK : V ≤ K := hvx
  have htail : V^2/(2*t) ≤ δ*n := by
    have h1 := div_le_div_of_nonneg_right (pow_le_pow_left₀ v0 vK 2) (by positivity : 0 ≤ 2*t)
    linarith
  have bench := (hB n (by omega)).trans ((h n).2 _ (icoBenchmarkFree n))
  have low : 2*(n:ℝ)/3 + 5/3 - δ ≤ icoRad (G n) := by linarith
  have low' : 2*(n:ℝ)/3 ≤ icoRad (G n) := by linarith
  have hnrad := mul_le_mul_of_nonneg_right low hn0.le
  have hvrad := mul_le_mul_of_nonneg_right low' v0
  have hsharp := hS n (by omega)
  have htlin := mul_le_mul_of_nonneg_left (hc n (by omega)) ht.le
  have htCn := mul_le_mul_of_nonneg_right htC hn0.le
  have cross := momCross (G n) (c n) x hn0
  have cut := icoCutQuadratic (c n) x
  rw [hx] at cut
  have tay := icoEditTaylor (G n) (c n) x t ht
  rw [eigQ _ _ hx he] at tay
  change icoRad (G n)*(n+V) ≤ _ + _ + _ + _ + V^2/(2*t) at tay
  change _ ≤ 2*(n:ℝ)/3*V + _ at cross
  have hδεn := mul_le_mul_of_nonneg_right hδε hn0.le
  apply le_of_mul_le_mul_right (a:=(n:ℝ)/6) _ (by positivity)
  nlinarith only [hnrad,hvrad,hsharp,htlin,htCn,cross,cut,tay,htail,hδεn,mul_nonneg hδ.le hn0.le]
