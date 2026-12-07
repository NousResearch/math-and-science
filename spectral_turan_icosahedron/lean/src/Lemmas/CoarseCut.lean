import Lemmas.FurediStable
import Lemmas.SparseWeightedFour
import Lemmas.PerronCutTransfer
import Lemmas.MaxCutTransfer
import Lemmas.BenchmarkLower
import Lemmas.BenchmarkFree
open scoped Classical

theorem icoCoarseCut (G : IcoGraphs) (h : ∀ n, icoBest (G n)) : ∃ c : IcoCuts, icoMaxCut G c ∧ icoBalanced c ∧ icoCoarse G c := by
  apply icoMaxCutTransfer; intro ε hε
  let b := min (ε/16) 1
  have bp : 0 < b := lt_min (by positivity) zero_lt_one
  have b1 : b ≤ 1 := min_le_right _ _
  have be : b ≤ ε/16 := min_le_left _ _
  let t := b^2/2
  have tp : 0 < t := by dsimp [t]; positivity
  have root : Real.sqrt (2*t) = b := by rw [show 2*t=b^2 by dsimp [t];ring,Real.sqrt_sq bp.le]
  have err : t + 4*Real.sqrt (2*t) ≤ ε := by rw [root]; dsimp [t]; nlinarith only [be,mul_le_mul_of_nonneg_left b1 bp.le,bp]
  obtain ⟨η,hη,stable⟩ := icoFurediStable 3 (by decide) t tp
  obtain ⟨N,box⟩ := icoSparseWeightedFour η hη
  obtain ⟨M,bench⟩ := icoBenchmarkLower
  refine ⟨max 20 (max N M),fun n hn => ?_⟩
  have nn : (20:ℝ) ≤ n := by exact_mod_cast (show 20 ≤ n by omega)
  have low := (bench n (by omega)).trans ((h n).2 _ (icoBenchmarkFree n))
  have junk : 10 / ((n:ℝ)+5/2) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have hr : 2*(n:ℝ)/3 ≤ icoRad (G n) := by linarith only [low,junk]
  have f (x : Fin n → ℝ) (hx : ∀ v, 0 ≤ x v ∧ (n:ℝ)*x v ≤ 2) (hm : icoMass x Finset.univ = 1) : ∃ c : Fin n → Fin 3, icoEdgeMass (G n) x Finset.univ + icoMonoMass (G n) x c Finset.univ ≤ 2/3+t := by
    obtain ⟨c,hc⟩ := stable (G n) x (fun i => (hx i).1) Finset.univ hm.le (box n (by omega) _ x (h n).1 hx)
    refine ⟨c,?_⟩; rw [hm] at hc; norm_num at hc ⊢; linarith
  obtain ⟨c,hin,hd⟩ := icoPerronCutTransfer (by omega) (G n) hr t tp f
  refine ⟨c,hin.trans (mul_le_mul_of_nonneg_right err (sq_nonneg _)),?_⟩
  apply le_trans _ hd; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); linarith
