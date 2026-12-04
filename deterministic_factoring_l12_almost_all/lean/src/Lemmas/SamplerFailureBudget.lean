import Lemmas.SamplerFixedPrime
import Lemmas.SourceExceptionBudgetSampler
import Lemmas.BadDivisorCount
namespace V7
open Real
noncomputable section
set_option maxHeartbeats 1500000 in
/-- Finite division into prime powers, bad least primes and good least primes, for the actual executable search. The marked-fiber premise is explicit. -/
theorem samplerFailureBudget (hspec : Spectral) : ∃ K L : ℝ, 0<K ∧ 0<L ∧ ∀ (X U D : ℕ) (Z : ℝ) (S : Finset ℕ),
  16≤X → 4≤U → U≤X → ⌈exp 1*Z⌉₊ ≤ U → exp 4 ≤ Z → samplerErr K Z X ≤ 1/8 → exp 4 ≤ (U:ℝ)/4 → samplerErr L ((U:ℝ)/4) 1 ≤ 1/2 → 16*scale X 3+1 ≤ (U:ℝ) → scale X 2 ≤ (U:ℝ) →
  (∀ P≥U, ((badPrimes P).card:ℝ) ≤ (P:ℝ)^(2/3:ℝ)) →
  (∀ (p : ℕ) [Fact p.Prime], U<p → p≤X → good p → ∀ v : ZMod p, ¬ IsSquare v → ∃ a ∈ ({1,v}:Finset (ZMod p)), (p:ℝ)/scale p 3 ≤ ((fiber p a).card:ℝ)) →
  (∀ N∈S, 4≤N ∧ N≤X ∧ ¬ N.Prime ∧ search D N=0 ∧ ⌈exp 1*Z⌉₊ ≤ N.size^6 ∧ U ≤ cutoff D N) →
  (S.card:ℝ) ≤ (X.sqrt:ℝ)*X.size + (X:ℝ)*(U:ℝ)^(-(1/3):ℝ)*(1-(2:ℝ)^(-(1/3):ℝ))⁻¹ + 28800*L^2*X*(log X)^6*scale X 3/U * (⌈exp 1*Z⌉₊:ℝ) * (1+log X) := by
  classical
  obtain ⟨K,L,hK,hL,H⟩ := samplerFixedPrime hspec
  refine ⟨K,L,hK,hL,?_⟩; intro X U D Z S hX hU hu hcap hZ hZX hY hY1 h3 h2 hbad hmark hS
  let R := ⌈exp 1*Z⌉₊
  let C := 28800*L^2*X*(log X)^6*scale X 3/U
  have ss (c : ℝ) (x : ℕ) : 0<scale x c := exp_pos _
  have cpos : 0 ≤ C := by dsimp [C];positivity [ss 3 X]
  let A := S.filter IsPrimePow
  let B := S.filter (fun N => ¬ good N.minFac)
  let P := (Finset.Ioc U X).filter (fun p => p.Prime ∧ good p)
  let T (p : ℕ) := S.filter (fun N => N.minFac=p ∧ ¬ IsPrimePow N)
  have least (N : ℕ) (hN : N∈S) : U<N.minFac ∧ N.minFac≤X ∧ N.minFac.Prime := by
    obtain ⟨h4,hNX,hn,hf,_,hcut⟩ := hS N hN
    exact ⟨hcut.trans_lt ((searchFailsIff h4 hn).mp hf).1,(Nat.minFac_le (by omega)).trans hNX,Nat.minFac_prime (by omega)⟩
  have hA : (A.card:ℝ) ≤ (X.sqrt:ℝ)*X.size := by
    exact_mod_cast sourceExceptionBudgetCounts X A (fun N hN => by obtain ⟨hS',hpp⟩ := Finset.mem_filter.mp hN;exact ⟨(hS N hS').2.1,(hS N hS').2.2.1,hpp⟩)
  have hB := badDivisorCount X U (by omega) hbad B (by
    intro N hN;obtain ⟨hS',hbad'⟩ := Finset.mem_filter.mp hN;obtain ⟨hl,_,hpp⟩ := least N hS';obtain ⟨h4,hNX,_⟩ := hS N hS'
    exact ⟨by omega,hNX,N.minFac,hl.le,hpp,hbad',Nat.minFac_dvd N⟩)
  have cover : S ⊆ A ∪ B ∪ P.biUnion T := by
    intro N hN;by_cases ha : IsPrimePow N
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hN,ha⟩))
    by_cases hb : good N.minFac
    · obtain ⟨hl,hx,hp⟩ := least N hN
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨N.minFac,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hl,hx⟩,hp,hb⟩,Finset.mem_filter.mpr ⟨hN,rfl,ha⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hN,hb⟩))
  have hZ1 : samplerErr K Z 1 ≤ 1/2 := (samplerErr_mono_mod hK.le (by decide : 0<1) (by omega : 1≤X)).trans (by linarith)
  have hh (p : ℕ) (hp : p∈P) : ((T p).card:ℝ) ≤ ((R:ℝ)*C)*(p:ℝ)⁻¹ := by
    obtain ⟨hi,hp',hg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hup,hpx⟩ := Finset.mem_Ioc.mp hi
    let : Fact p.Prime := ⟨hp'⟩
    have hp2 : 2<p := by omega
    have hl := exceptionScale_mono (by omega : 2≤p) hpx (by norm_num : (0:ℝ)≤3)
    have hx3 : 16*scale p 3+1 ≤ (U:ℝ) := by linarith only [hl,h3]
    have bound := H X D p ((U:ℝ)/4) Z (T p) hp2 (hx3.trans_lt (by exact_mod_cast hup)) (hcap.trans_lt hup) hZ hZ1 hZX hY hY1 (hmark p hup hpx hg) (by
      intro N hN;obtain ⟨hS',hm,hpp⟩ := Finset.mem_filter.mp hN;obtain ⟨h4,hNX,_,hf,hsz,hcut⟩ := hS N hS'
      have hc : (U:ℝ)≤cutoff D N := by exact_mod_cast hcut
      have he : exp 1*((U:ℝ)/4) ≤ U := by nlinarith only [mul_le_mul_of_nonneg_right exp_one_lt_three.le (Nat.cast_nonneg (α:=ℝ) U),Nat.cast_nonneg (α:=ℝ) U]
      exact ⟨h4,hNX,hm,hpp,hf,hsz,hx3.trans hc,he.trans hc,(exceptionScale_mono (by omega : 2≤p) hpx (by norm_num)).trans (h2.trans hc)⟩)
    have hUr : (0:ℝ)<U := by positivity
    have he := (le_div_iff₀ hUr).mpr (exceptionSamplerSquared hX hU hu (show 0<floorModulus p by unfold floorModulus;positivity) ((exceptionModulusBound hp'.pos).trans (Nat.mul_le_mul_left 8 hpx)) L)
    have hn : 288*(X:ℝ)*(samplerErr L ((U:ℝ)/4) (floorModulus p))^2*scale p 3 ≤ C := calc
      _ ≤ 288*(X:ℝ)*(100*L^2*(log X)^6/U)*scale X 3 := mul_le_mul (mul_le_mul_of_nonneg_left he (by positivity)) hl (ss _ _).le (by positivity)
      _ = C := by dsimp [C];ring
    apply bound.trans
    rw [div_eq_mul_inv,mul_assoc (R:ℝ) C]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn (by positivity)) (Nat.cast_nonneg _)
  have sub : P ⊆ Finset.Ioc 0 X := by intro p hp;have h := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1;exact Finset.mem_Ioc.mpr ⟨by omega,h.2⟩
  have hT : ((P.biUnion T).card:ℝ) ≤ (R:ℝ)*C*(1+log X) := calc
    _ ≤ ∑ p∈P, ((T p).card:ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p∈P, ((R:ℝ)*C)*(p:ℝ)⁻¹ := Finset.sum_le_sum hh
    _ = ((R:ℝ)*C)*∑ p∈P, (p:ℝ)⁻¹ := by rw [←Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exceptionHarmonic X P sub) (by positivity)
  have cnt : S.card ≤ A.card+B.card+(P.biUnion T).card := (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_right (Finset.card_union_le ..) _))
  have castCnt : (S.card:ℝ) ≤ (A.card:ℝ)+(B.card:ℝ)+((P.biUnion T).card:ℝ) := by exact_mod_cast cnt
  change (S.card:ℝ) ≤ _ + _ + C*(R:ℝ)*(1+log X)
  rw [mul_comm C (R:ℝ)]
  exact castCnt.trans (add_le_add (add_le_add hA hB) hT)
end
end V7
