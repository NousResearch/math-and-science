import Lemmas.MaxCutLocal
import Lemmas.TransversalProduct
open scoped Classical
noncomputable section

def icoRich {n : ℕ} (G : SimpleGraph (Fin n)) (c : Fin n → Fin 3) := Finset.univ.filter (fun v => (n:ℝ)/1000 ≤ icoPartDegree G c v (c v))

theorem icoRichCut (G : IcoGraphs) (c : IcoCuts) (hf : ∀ n, icoFree (G n)) (hm : icoMaxCut G c) (hb : icoBalanced c) (he : icoCoarse G c) : icoEv (fun n => (icoRich (G n) (c n)).card < 4000000000) := by
  obtain ⟨N,hN⟩ := icoTransversalProduct G c hf hb he 4000000000 1 (by norm_num)
  refine ⟨N+1, fun n hn => ?_⟩
  by_contra! hbad
  obtain ⟨S,hS,sz⟩ := Finset.exists_subset_card_eq hbad
  have cap := hN n (by omega) S sz.le
  let p := icoMaskDensity (G n) (c n) ∅
  have low (v : Fin n) (hv : v ∈ S) (i : Fin 3) : (1:ℝ)/1000 ≤ p v i := by
    have deg := (Finset.mem_filter.mp (hS hv)).2
    have loc := icoMaxCutLocal (G n) (c n) (hm n) v i
    have dl : (n:ℝ)/1000 ≤ icoPartDegree (G n) (c n) v i := deg.trans (by exact_mod_cast loc)
    let A := icoPart (c n) i
    have top : icoPartDegree (G n) (c n) v i ≤ A.card := Finset.card_filter_le ..
    have pos : (0:ℝ) < A.card := by have t : (icoPartDegree (G n) (c n) v i:ℝ) ≤ A.card := by exact_mod_cast top
                                    have nn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
                                    linarith
    have ac : (A.card:ℝ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ A : A.card ≤ n)
    change _ ≤ icoMaskDensity _ _ _ _ _; simp only [icoMaskDensity,Finset.sdiff_empty]; apply (le_div_iff₀ pos).mpr; change _ ≤ (icoPartDegree (G n) (c n) v i:ℝ); linarith
  have each (v) (hv : v ∈ S) : (1:ℝ)/1000 * (1/1000) * (1/1000) ≤ p v 0*p v 1*p v 2 := by
    have e := mul_le_mul (low v hv 0) (low v hv 1) (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/1000).trans (low v hv 0))
    exact mul_le_mul e (low v hv 2) (by norm_num) (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1/1000).trans (low v hv 0)) ((by norm_num : (0:ℝ) ≤ 1/1000).trans (low v hv 1)))
  have s := Finset.sum_le_sum each
  change (∑ v ∈ S, p v 0*p v 1*p v 2) ≤ _ at cap
  simp only [Finset.sum_const,nsmul_eq_mul,sz,Nat.cast_ofNat] at s; linarith
