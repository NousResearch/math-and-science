import Lemmas.EnergyFinish
import Lemmas.RichCut
import Lemmas.IntSplitRich
open scoped Classical
noncomputable section

private theorem editDegreeFormula {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) (v : Fin n) : icoEdDeg G c v + icoDeg G v + (icoPart c (c v)).card = n + 2*(icoPartDegree G c v (c v):ℝ) := by
  unfold icoEdDeg icoDeg icoPartDegree icoPart
  simp only [Finset.filter_filter,← Finset.sum_boole,Finset.mul_sum,mul_ite,mul_zero]
  rw [show (n:ℝ) = ∑ _w : Fin n, (1:ℝ) by simp]
  simp only [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro w _; by_cases eq : c w = c v <;> by_cases adj : G.Adj v w <;> simp [eq,adj] <;> norm_num

theorem icoLinearStage (G : IcoGraphs) (c : IcoCuts) (h : ∀ n, icoBest (G n)) (hm : icoMaxCut G c) (hb : icoBalanced c) (he : icoCoarse G c) : icoLin G c ∧ icoMinDeg G ∧ icoVariance G := by
  let hf (n : ℕ) := (h n).1
  obtain ⟨A,hA⟩ := icoRichCut G c hf hm hb he
  obtain ⟨B,hB⟩ := hb (1/1000) (by norm_num)
  obtain ⟨C,hC⟩ := icoSwitchMinDeg G c h hb he (1/1000) (by norm_num)
  apply icoEnergyFinish G c h hb he
  refine ⟨4000000003,max 1000000000000 (max A (max B C)),fun n hn => ?_⟩
  let R := icoRich (G n) (c n)
  let D := (n:ℝ)/250
  have nn : (1000000000000:ℝ) ≤ n := by exact_mod_cast (show 1000000000000 ≤ n by omega)
  have rsmall : (R.card:ℝ) ≤ 4000000000 := by exact_mod_cast (hA n (by omega)).le
  have hr : (R.card:ℝ) ≤ D := by dsimp [D]; linarith only [nn,rsmall]
  have hs (i : Fin 3) : |((icoPart (c n) i).card:ℝ)-n/3| ≤ D := by dsimp [D]; linarith only [hB n (by omega) i,nn]
  have hed (v : Fin n) (hv : v ∉ R) : icoEdDeg (G n) (c n) v ≤ D := by
    have small : (icoPartDegree (G n) (c n) v (c n v):ℝ) < (n:ℝ)/1000 := by simpa [R,icoRich] using hv
    have deg := hC n (by omega) v
    have bal := (abs_le.mp (hB n (by omega) (c n v))).1
    have eq := editDegreeFormula (G n) (c n) v
    dsimp [D]; linarith only [eq,small,deg,bal]
  have single (a : Fin 3) : icoInt (G n) (c n) (icoPart (c n) a \ R) ≤ n := by
    have others : ∃ b e : Fin 3, b ≠ a ∧ e ≠ a ∧ e ≠ b := by fin_cases a <;> decide
    obtain ⟨b,e,ab,ae,be⟩ := others
    have s := icoSingleBudget (G n) (c n) R ∅ (Finset.empty_subset _) a b e ab ae be D (by dsimp [D]; positivity) (hf n) hed hs hr (by dsimp [D]; linarith only [nn])
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,zero_mul,add_zero] at s; dsimp [D] at s; linarith only [s,nn]
  have sum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => single i
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at sum
  have cut := icoIntSplitRich (G n) (c n) R
  nlinarith only [cut,sum,mul_le_mul_of_nonneg_right rsmall (Nat.cast_nonneg n)]
