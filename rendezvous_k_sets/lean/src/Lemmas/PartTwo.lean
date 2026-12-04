import Lemmas.SmallSink
import Lemmas.TripleClosed
namespace RendezvousKSets
variable {n : ℕ} {α : Type} [Fintype α]

theorem rdv3_combinatorial (A : DFA n α) (hn : 5 ≤ n) (hs : IsSynchronizing A) : ∃ L : ℕ, HasRendezvous A 3 L ∧ (L:ℝ) ≤ (3-Real.sqrt 5)/4*(n:ℝ)^2 + (3/2:ℝ)*n := by
  obtain ⟨C,hne,hC,hr,hin⟩ := sink_component A hs
  obtain ⟨_,_,_,_,hp⟩ := restrict_component A hs C hne hC hr
  by_cases hc : 3 ≤ C.card
  · exact rdv3_closed_bound A hn hs C hc hC hr hp
  have hw := small_sink_bound A C hne hC hin hp 3 (by omega) (by omega)
  refine ⟨_,hw,?_⟩
  have pos := Finset.card_pos.mpr hne
  have c1 : 3-C.card ≤ 2 := by omega
  have c2 : (C.card+1).choose 3 ≤ 1 := (Nat.choose_le_choose 3 (show C.card+1 ≤ 3 by omega)).trans_eq (Nat.choose_self 3)
  have hL : (3-C.card)*(n-C.card)+(C.card+1).choose 3 ≤ 2*n := by
    have H := Nat.mul_le_mul_right (n-C.card) c1
    omega
  have H : (( (3-C.card)*(n-C.card)+(C.card+1).choose 3 : ℕ):ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast hL
  have root : Real.sqrt 5 ≤ (5/2:ℝ) := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
  have hnr : (5:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr root) (sq_nonneg (n:ℝ)), mul_nonneg (by linarith : 0 ≤ (n:ℝ)-4) (by positivity : 0 ≤ (n:ℝ))]

theorem rdv5_combinatorial (n : ℕ) (α : Type) [Fintype α] (A : DFA n α) (hn : 5 ≤ n) (hs : IsSynchronizing A) : ∃ L : ℕ, HasRendezvous A 5 L ∧ (L:ℝ) ≤ (5-Real.sqrt 5)/4*(n:ℝ)^2+2*(n:ℝ)+6 := by
  obtain ⟨L,hL,hb⟩ := rdv3_combinatorial A hn hs
  refine ⟨_,rdv5_le_rdv3_add n α A hn hs L hL,?_⟩
  have h : (n.choose 2 : ℝ) ≤ (n:ℝ)^2/2 := by
    rw [Nat.choose_two_right]
    apply le_trans Nat.cast_div_le
    push_cast
    have e : ((n-1 : ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n 1
    nlinarith [mul_nonneg (by positivity : 0 ≤ (n:ℝ)) (sub_nonneg.mpr e)]
  push_cast
  nlinarith
end RendezvousKSets
