import Lemmas.SpectralPrimeSampler
import Lemmas.FloorCellDensity
import Lemmas.CofactorLift
import Lemmas.SearchFloorHit
namespace V7
noncomputable section
/-- The good-prime exception bound for one fixed (p,s,a,j); the separating prime q can vary with N. -/
theorem samplerSliceCount (hspec : Spectral) : ∃ K : ℝ, 0<K ∧ ∀ (X D p s a j : ℕ) [Fact p.Prime] (Y : ℝ) (S : Finset ℕ),
  2 < p → 2 ≤ s → s < p → 0 < a → a < p → 0 < j → j < p → IsSquare (s : ZMod p) → (targetCell p a s j).Nonempty →
  p*p ≤ X → Real.exp 4 ≤ Y → samplerErr K Y 1 ≤ 1/2 →
  (∀ N ∈ S, 4 ≤ N ∧ N ≤ X ∧ Odd N ∧ p ∣ N ∧ search D N = 0 ∧ s ≤ N.size^6 ∧ a ≤ N.size^6 ∧ j ≤ cutoff D N ∧ Real.exp 1*Y ≤ (cutoff D N:ℝ) ∧ scale p 2 ≤ (cutoff D N:ℝ) ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ q ∣ N ∧ ¬ IsSquare (s:ZMod q)) →
  (S.card:ℝ)*((targetCell p a s j).card:ℝ) ≤ 144*(X:ℝ)*(samplerErr K Y (floorModulus p))^2 := by
  classical
  obtain ⟨K,hK,H⟩ := spectralPrimeSampler hspec
  refine ⟨K,hK,?_⟩; intro X D p s a j _ Y S ho hs hsp ha hap hj hjp hsq hT hX hY hsmall hS
  let M := floorModulus p
  let A := targetCell p a s j
  let B := Finset.univ.filter (fun z : (ZMod M)ˣ => floorCell z ∈ A)
  let T := Finset.univ.filter (fun z : (ZMod M)ˣ => ∃ N ∈ S,(z:ZMod M)=(N/p:ℕ))
  have hp : 0<p := by omega
  have hM : 0<M := by dsimp [M,floorModulus];positivity
  have hM1 : M≠1 := by dsimp [M,floorModulus];rw [pow_add];norm_num
  have hM8 : M ≤ 8*p := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.size_pos.mpr hp).ne'
    have he := Nat.lt_size.mp (by omega : l<p.size)
    dsimp [M,floorModulus];rw [hl,pow_add,pow_succ];norm_num;nlinarith
  have hG : Fintype.card (ZMod M)ˣ ≤ M := (ZMod.card_units_eq_totient M).le.trans (Nat.totient_le M)
  have hden : 2*A.card ≤ B.card := floorCellDensity p A
  have hb : B.Nonempty := Finset.card_pos.mp (by have := hT.card_pos; change 0<A.card at this;omega)
  have hc (r : ℕ) (hr : r∈samplerPrimes Y) : r.Coprime M := (Nat.coprime_two_right.mpr (Finset.mem_filter.mp hr).2.2).pow_right _
  have hmiss (z : (ZMod M)ˣ) (hz : z∈T) (r : ℕ) (hr : r∈samplerPrimes Y) (u : (ZMod M)ˣ) (hu : (u:ZMod M)=r) : u*z∉B := by
    intro hit
    obtain ⟨N,hN,hzN⟩ := (Finset.mem_filter.mp hz).2
    obtain ⟨h4,hNX,_,hd,fail,hss,haa,hjj,hrU,hU,q,hq,hpq,hqd,hsep⟩ := hS N hN
    let : Fact q.Prime := ⟨hq⟩
    have hn0 : 0<N := by omega
    have hn := Nat.not_prime_of_dvd_of_lt hd (by omega) (hpq.trans_le (Nat.le_of_dvd hn0 hqd))
    have hcell := (Finset.mem_filter.mp hit).2
    change ((p*((((u*z):(ZMod M)ˣ):ZMod M).val)/M : ℕ) : ZMod p) ∈ A at hcell
    rw [Units.val_mul,hu,hzN,← Nat.cast_mul,ZMod.val_natCast] at hcell
    obtain ⟨hrr,hrp,hro⟩ := Finset.mem_filter.mp hr
    have hrmax : r ≤ cutoff D N := (Nat.le_of_lt_succ (Finset.mem_range.mp hrr)).trans (Nat.ceil_le.mpr hrU)
    exact searchFloorHit h4 hn (Nat.mul_div_cancel' hd).symm hqd ho hpq ⟨Nat.size_pos.mpr hp,Nat.size_le_size (Nat.le_of_dvd hn0 hd)⟩ ⟨hs,hss,hsp⟩ ⟨ha,haa,hap⟩ ⟨hj,hjj,hjp⟩ ⟨hrp.pos,hrmax,Nat.odd_iff.mp hro⟩ hsq hsep hcell hU fail
  have Hs := H Y M hM1 hY hsmall B T hb hc hmiss
  have lift := cofactorLift (X:=X) (p:=p) S T (by
    intro N hN;obtain ⟨_,hNX,hodd,hd,_⟩ := hS N hN
    let z : (ZMod M)ˣ := ZMod.unitOfCoprime (N/p) ((Nat.coprime_two_right.mpr (hodd.of_dvd_nat (Nat.div_dvd_of_dvd hd))).pow_right _)
    have hz : (z:ZMod M) = (N/p:ℕ) := ZMod.coe_unitOfCoprime ..
    exact ⟨hd,hNX,z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,N,hN,hz⟩,hz⟩)
  let E := samplerErr K Y M
  let G : ℝ := Fintype.card (ZMod M)ˣ
  have hg : 0<G := by dsimp [G];positivity
  have hgM : G ≤ (M:ℝ) := by dsimp only [G];exact_mod_cast hG
  have hdR : 2*(A.card:ℝ) ≤ (B.card:ℝ) := by exact_mod_cast hden
  have htR : (T.card:ℝ)*(2*(A.card:ℝ)) ≤ G^2*(2*E)^2 := by
    apply (mul_le_mul_of_nonneg_left hdR (Nat.cast_nonneg _)).trans
    change (T.card:ℝ)*((B.card:ℝ)/G) ≤ G*(2*E)^2*(1-(B.card:ℝ)/G) at Hs
    have hle : (1-(B.card:ℝ)/G) ≤ 1 := sub_le_self _ (by positivity)
    have h' := Hs.trans ((mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ G*(2*E)^2)).trans_eq (mul_one _))
    have h'' := mul_le_mul_of_nonneg_right h' hg.le
    field_simp [hg.ne'] at h''; nlinarith only [h'']
  have htM : (T.card:ℝ)*(2*(A.card:ℝ)) ≤ (M:ℝ)^2*(2*E)^2 := htR.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hg.le hgM _) (sq_nonneg _))
  have hL : (S.card:ℝ) ≤ (T.card:ℝ)*(((X/(p*M):ℕ):ℝ)+1) := by exact_mod_cast lift
  have hrX : (p:ℝ)*p ≤ X := by exact_mod_cast hX
  have hrM : (M:ℝ) ≤ 8*p := by exact_mod_cast hM8
  have hpp : (0:ℝ)<p := by exact_mod_cast hp
  have hMM : (0:ℝ)<M := by exact_mod_cast hM
  have hquot : (((X/(p*M):ℕ):ℝ)+1)*(M:ℝ)^2 ≤ 72*(X:ℝ) := by
    have h1 : ((X/(p*M):ℕ):ℝ)*(p*M:ℕ) ≤ X := by exact_mod_cast Nat.div_mul_le_self X (p*M)
    push_cast at h1
    have h2 := mul_le_mul_of_nonneg_right h1 hMM.le
    have h3 := mul_le_mul_of_nonneg_left hrM (Nat.cast_nonneg X)
    have h4 : (((X/(p*M):ℕ):ℝ)*(M:ℝ)^2) ≤ 8*X := by apply (mul_le_mul_iff_left₀ hpp).mp;nlinarith only [h2,h3]
    nlinarith only [h4,hrX,mul_self_le_mul_self hMM.le hrM]
  change (S.card:ℝ)*(A.card:ℝ) ≤ 144*(X:ℝ)*E^2
  nlinarith only [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg A.card),mul_le_mul_of_nonneg_left htM (show 0 ≤ (((X/(p*M):ℕ):ℝ)+1) by positivity),mul_le_mul_of_nonneg_right hquot (sq_nonneg (2*E))]
end
end V7
