import Lemmas.SamplerChartSlice
import Lemmas.SamplerSigns
namespace V7
noncomputable section
lemma samplerErr_mono_mod {K Z : ℝ} (hK : 0 ≤ K) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : samplerErr K Z m ≤ samplerErr K Z n := by
  unfold samplerErr; apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (by norm_num))
private theorem otherPrime {N p : ℕ} (h4 : 4≤N) (hp : N.minFac=p) (hn : ¬ IsPrimePow N) : ∃ q, q.Prime ∧ p<q ∧ q∣N ∧ p*q≤N := by
  have hpp : p.Prime := hp ▸ Nat.minFac_prime (by omega : N≠1)
  have hd : p∣N := hp ▸ Nat.minFac_dvd N
  have ex : ∃ q, q.Prime ∧ q∣N ∧ q≠p := by
    by_contra! hno;exact hn (isPrimePow_iff_unique_prime_dvd.mpr ⟨p,⟨hpp,hd⟩,fun q hq => hno q hq.1 hq.2⟩)
  obtain ⟨q,hq,hqd,hne⟩ := ex
  have hle := Nat.minFac_le_of_dvd hq.two_le hqd
  exact ⟨q,hq,by omega,hqd,Nat.le_of_dvd (by omega) (((Nat.coprime_primes hpp hq).mpr hne.symm).mul_dvd_of_dvd_of_dvd hd hqd)⟩
/-- Only the small separating index is summed; neither the chart index nor the second prime costs a factor. -/
theorem samplerFixedPrime (hspec : Spectral) : ∃ K L : ℝ, 0<K ∧ 0<L ∧ ∀ (X D p : ℕ) [Fact p.Prime] (Y Z : ℝ) (S : Finset ℕ),
  2<p → 16*scale p 3+1 < p → ⌈Real.exp 1*Z⌉₊ < p → Real.exp 4 ≤ Z → samplerErr K Z 1 ≤ 1/2 → samplerErr K Z X ≤ 1/8 → Real.exp 4 ≤ Y → samplerErr L Y 1 ≤ 1/2 →
  (∀ v : ZMod p, ¬ IsSquare v → ∃ a ∈ ({1,v}:Finset (ZMod p)), (p:ℝ)/scale p 3 ≤ ((fiber p a).card:ℝ)) →
  (∀ N∈S, 4≤N ∧ N≤X ∧ N.minFac=p ∧ ¬ IsPrimePow N ∧ search D N=0 ∧ ⌈Real.exp 1*Z⌉₊ ≤ N.size^6 ∧ 16*scale p 3+1 ≤ (cutoff D N:ℝ) ∧ Real.exp 1*Y ≤ (cutoff D N:ℝ) ∧ scale p 2 ≤ (cutoff D N:ℝ)) →
  (S.card:ℝ) ≤ (⌈Real.exp 1*Z⌉₊:ℝ)*(288*(X:ℝ)*(samplerErr L Y (floorModulus p))^2*scale p 3/(p:ℝ)) := by
  classical
  obtain ⟨K,hK,sg⟩ := samplerSigns hspec
  obtain ⟨L,hL,sl⟩ := samplerChartSlice hspec
  refine ⟨K,L,hK,hL,?_⟩; intro X D p _ Y Z S hp hlarge hcap hZ hZ1 hZX hY hY1 hmark hS
  let R := ⌈Real.exp 1*Z⌉₊
  let C := 288*(X:ℝ)*(samplerErr L Y (floorModulus p))^2*scale p 3/(p:ℝ)
  have hC : 0 ≤ C := by dsimp [C,scale];positivity
  rcases S.eq_empty_or_nonempty with hempty|⟨N₀,h₀⟩
  · subst S;simp only [Finset.card_empty,Nat.cast_zero];exact mul_nonneg (by positivity) hC
  have signs (N : ℕ) (hN : N∈S) : ∃ q : ℕ, q.Prime ∧ p<q ∧ q∣N ∧ p*q≤X ∧ (∃ s ∈ samplerPrimes Z, IsSquare (s : ZMod p) ∧ ¬ IsSquare (s : ZMod q)) ∧ (∃ v ∈ samplerPrimes Z, ¬ IsSquare (v : ZMod p)) := by
    obtain ⟨h4,hNX,hm,hn,_⟩ := hS N hN
    obtain ⟨q,hq,hpq,hd,hsize⟩ := otherPrime h4 hm hn
    let : Fact q.Prime := ⟨hq⟩
    exact ⟨q,hq,hpq,hd,hsize.trans hNX,sg p q Z hp hpq hcap hZ hZ1 ((samplerErr_mono_mod hK.le (Nat.mul_pos (by omega) hq.pos) (hsize.trans hNX)).trans hZX)⟩
  have small (r : ℕ) (hr : r∈samplerPrimes Z) : 2≤r ∧ r≤R := ⟨(Finset.mem_filter.mp hr).2.1.two_le,Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)⟩
  obtain ⟨q₀,_,h₀q,_,h₀x,_,v,hv,hnv⟩ := signs N₀ h₀
  have hpX : p*p≤X := (Nat.mul_le_mul_left p h₀q.le).trans h₀x
  obtain ⟨aa,haa,hfiber⟩ := hmark v hnv
  have hAa : ∃ a : ℕ, 0<a ∧ a≤R ∧ aa=(a:ZMod p) := by
    rcases Finset.mem_insert.mp haa with rfl|ha
    · exact ⟨1,by omega,by have := small v hv;omega,by simp⟩
    · exact ⟨v,by have := small v hv;omega,(small v hv).2,Finset.mem_singleton.mp ha⟩
  obtain ⟨a,ha,haR,rfl⟩ := hAa
  let I := (Finset.Icc 1 R).filter (fun s => s∈samplerPrimes Z ∧ IsSquare (s:ZMod p))
  let T (s : ℕ) := S.filter (fun N => ∃ q : ℕ, q.Prime ∧ p<q ∧ q∣N ∧ ¬ IsSquare (s:ZMod q))
  have cov : S ⊆ I.biUnion T := by
    intro N hN;obtain ⟨q,hq,hpq,hd,_,⟨s,hs,hsp,hsq⟩,_⟩ := signs N hN
    exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by have := small s hs;omega,(small s hs).2⟩,hs,hsp⟩,Finset.mem_filter.mpr ⟨hN,q,hq,hpq,hd,hsq⟩⟩
  have each (s : ℕ) (hi : s∈I) : ((T s).card:ℝ) ≤ C := by
    obtain ⟨_,hs,hsp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hs2,hsR⟩ := small s hs
    apply sl X D p s a Y (T s) hp hs2 (hsR.trans_lt hcap) ha (haR.trans_lt hcap) hsp hfiber hlarge hpX hY hY1
    intro N hN;obtain ⟨hS',hq⟩ := Finset.mem_filter.mp hN
    obtain ⟨h4,hNX,hm,_,hfail,hRN,hj,hr,hsc⟩ := hS N hS'
    have odd : Odd N := Nat.not_even_iff_odd.mp (by intro h;have := (Nat.minFac_eq_two_iff N).mpr (even_iff_two_dvd.mp h);omega)
    exact ⟨h4,hNX,odd,hm ▸ Nat.minFac_dvd N,hfail,hsR.trans hRN,haR.trans hRN,hj,hr,hsc,hq⟩
  have hcnt := (Finset.card_le_card cov).trans Finset.card_biUnion_le
  have hsum : (S.card:ℝ) ≤ ∑ s∈I, ((T s).card:ℝ) := by exact_mod_cast hcnt
  have hc : I.card ≤ R := (Finset.card_le_card (Finset.filter_subset ..)).trans (by simp [Nat.card_Icc])
  calc (S.card:ℝ) ≤ ∑ s∈I, C := hsum.trans (Finset.sum_le_sum each)
       _ = (I.card:ℝ)*C := by simp
       _ ≤ (R:ℝ)*C := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hC
end
end V7
