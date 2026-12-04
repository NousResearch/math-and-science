import Lemmas.SamplerSliceCount
namespace V7
noncomputable section
/-- Use a single deterministic chart index for the entire (p,a,s) slice. -/
theorem samplerChartSlice (hspec : Spectral) : ∃ K : ℝ, 0<K ∧ ∀ (X D p s a : ℕ) [Fact p.Prime] (Y : ℝ) (S : Finset ℕ),
  2 < p → 2 ≤ s → s < p → 0 < a → a < p → IsSquare (s : ZMod p) → (p:ℝ)/scale p 3 ≤ ((fiber p a).card:ℝ) → 16*scale p 3+1 < p → p*p ≤ X → Real.exp 4 ≤ Y → samplerErr K Y 1 ≤ 1/2 →
  (∀ N ∈ S, 4 ≤ N ∧ N ≤ X ∧ Odd N ∧ p ∣ N ∧ search D N = 0 ∧ s ≤ N.size^6 ∧ a ≤ N.size^6 ∧ 16*scale p 3+1 ≤ (cutoff D N:ℝ) ∧ Real.exp 1*Y ≤ (cutoff D N:ℝ) ∧ scale p 2 ≤ (cutoff D N:ℝ) ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ N ∧ ¬ IsSquare (s:ZMod q)) →
  (S.card:ℝ) ≤ 288*(X:ℝ)*(samplerErr K Y (floorModulus p))^2*scale p 3/(p:ℝ) := by
  obtain ⟨K,hK,H⟩ := samplerSliceCount hspec
  refine ⟨K,hK,?_⟩; intro X D p s a _ Y S ho hs hsp ha hap hsq hG hlarge hX hY hsmall hS
  let g := (fiber p a).card
  let J := (16*p+g-1)/g
  let L := scale p 3
  change (p:ℝ)/L ≤ g at hG
  have hL : 0<L := Real.exp_pos _
  have hp : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hg : (0:ℝ)<g := (div_pos hp hL).trans_le hG
  have hJ : (J:ℝ) ≤ 16*L+1 := by
    apply (mul_le_mul_iff_left₀ hg).mp
    have natB : J*g ≤ 16*p+g := (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
    have realB : (J:ℝ)*g ≤ 16*p+g := by exact_mod_cast natB
    nlinarith only [realB,(div_le_iff₀ hL).mp hG]
  have hJp : J<p := by exact_mod_cast hJ.trans_lt hlarge
  have hs0 : (s:ZMod p)≠0 := mt (ZMod.natCast_eq_zero_iff s p).mp (Nat.not_dvd_of_pos_of_lt (by omega) hsp)
  obtain ⟨j,hj,hjJ,ht⟩ := chartHit p a s hs0 hsq (by exact_mod_cast hg) hJp
  let t := (targetCell p a s j).card
  have hgt : (g:ℝ) ≤ 2*(t:ℝ) := by exact_mod_cast ht
  have hcell := Finset.card_pos.mp (show 0 < t by exact_mod_cast (show (0:ℝ)<t by linarith))
  have hcnt := H X D p s a j Y S ho hs hsp ha hap hj (hjJ.trans_lt hJp) hsq hcell hX hY hsmall (by
    intro N hN;obtain ⟨h4,hNX,hodd,hd,fail,hss,haa,hjU,hrU,hU,hq⟩ := hS N hN
    have hjU' : j ≤ cutoff D N := by exact_mod_cast ((Nat.cast_le.mpr hjJ).trans (hJ.trans hjU))
    exact ⟨h4,hNX,hodd,hd,fail,hss,haa,hjU',hrU,hU,hq⟩)
  apply (le_div_iff₀ hp).mpr
  change (S.card:ℝ)*(t:ℝ) ≤ _ at hcnt
  have hpt : (p:ℝ) ≤ 2*(t:ℝ)*L := (div_le_iff₀ hL).mp (hG.trans hgt)
  nlinarith only [mul_le_mul_of_nonneg_left hpt (Nat.cast_nonneg (α:=ℝ) S.card),mul_le_mul_of_nonneg_right hcnt hL.le]
end
end V7
