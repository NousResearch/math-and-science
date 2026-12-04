import Lemmas.SmallSink
import Lemmas.StrongGeneral
namespace RendezvousKSets

theorem rdv_general_bound (n k : ℕ) (α : Type) [Fintype α] (A : DFA n α) (hk : 3 ≤ k) (hkn : k ≤ n) (hs : IsSynchronizing A) : ∃ L : ℕ, HasRendezvous A k L ∧ (L:ℝ) ≤ (8-Real.sqrt 19)/18 * ((k+2:ℝ)*(n:ℝ)^2) + 3*(k:ℝ)^2*(n:ℝ) + 3*(k:ℝ)^3 := by
  obtain ⟨C,hne,hC,hr,hin⟩ := sink_component A hs
  obtain ⟨B,hB,route,liftR,localPin⟩ := restrict_component A hs C hne hC hr
  have cp := pivot_constants.2.2.1
  have kr : (3:ℝ) ≤ k := by exact_mod_cast hk
  have kn : (0:ℝ) ≤ k := by positivity
  have nn : (0:ℝ) ≤ n := by positivity
  have smallOver : (k:ℝ)+2 ≤ 2*k := by linarith
  change ∃ L : ℕ, HasRendezvous A k L ∧ (L:ℝ) ≤ unitCoeff * (((k:ℝ)+2)*(n:ℝ)^2) + 3*(k:ℝ)^2*(n:ℝ) + 3*(k:ℝ)^3
  by_cases small : C.card ≤ k
  · have H := small_sink_bound A C hne hC hin localPin k small hkn
    refine ⟨_,H,?_⟩
    have ht := Nat.mul_le_mul (Nat.sub_le k C.card) (Nat.sub_le n C.card)
    have hbin := (Nat.choose_le_choose 3 (show C.card+1 ≤ k+1 by omega)).trans (Nat.choose_le_pow (k+1) 3)
    have bl : (k-C.card)*(n-C.card)+(C.card+1).choose 3 ≤ k*n+(k+1)^3 := Nat.add_le_add ht hbin
    have B' : (((k-C.card)*(n-C.card)+(C.card+1).choose 3:ℕ):ℝ) ≤ (k:ℝ)*n+((k:ℝ)+1)^3 := by exact_mod_cast bl
    have cube := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)+1) (show (k:ℝ)+1 ≤ 4/3*k by linarith) 3
    have nk := mul_nonneg (mul_nonneg (by linarith : 0 ≤ (k:ℝ)-1) kn) nn
    have extra : 0 ≤ unitCoeff * (((k:ℝ)+2)*(n:ℝ)^2) := by positivity
    nlinarith only [cube,nk,extra,B',mul_nonneg kn nn, pow_nonneg kn 3]
  · obtain ⟨L,hw,hl⟩ := rdv_strong_bound B hB route k hk (by omega)
    refine ⟨L,liftR k L hw,?_⟩
    have cn : (C.card:ℝ) ≤ n := by exact_mod_cast (show C.card ≤ n by simpa using C.card_le_univ)
    have muln := mul_le_mul_of_nonneg_left cn (by positivity : 0 ≤ (3/2:ℝ)*k)
    have sqn := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) cn 2) cp
    have P : growthPrice k C.card ≤ growthPrice k n := by unfold growthPrice; linarith
    have H := hl.trans (mul_le_mul_of_nonneg_left P (by positivity))
    have err := mul_le_mul_of_nonneg_right smallOver (show 0 ≤ (3/2:ℝ)*k*n+(3/2:ℝ)*(k:ℝ)^2 by positivity)
    unfold growthPrice at H; nlinarith only [err,H]
end RendezvousKSets
