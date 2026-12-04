import Lemmas.MarkedFibers
import Lemmas.ShiftCorrelation
import Lemmas.QuarticFibers
import Lemmas.SquareFibers
import Lemmas.ChartSecondMoment
namespace V7
noncomputable def targetCell (p : ℕ) [Fact p.Prime] (a s : ZMod p) (j : ℕ) : Finset (ZMod p) := by
  classical
  exact Finset.univ.filter (fun u => s*u^2-(s*(j:ZMod p)^2)^2-a*(s*(j:ZMod p)^2) ∈ fiber p a)
theorem chartHit (p : ℕ) [Fact p.Prime] (a s : ZMod p) (hs : s ≠ 0) (hq : IsSquare s) (hG : 0 < (fiber p a).card) (hJ : (16*p+(fiber p a).card-1)/(fiber p a).card < p) : ∃ j : ℕ, 1 ≤ j ∧ j ≤ (16*p+(fiber p a).card-1)/(fiber p a).card ∧ (fiber p a).card ≤ 2*(targetCell p a s j).card := by
  classical
  let G := fiber p a
  let J := (16*p+G.card-1)/G.card
  let S := Finset.Icc 1 J
  let c (j : ℕ) := (s*(j:ZMod p)^2)^2+a*(s*(j:ZMod p)^2)
  change 0 < G.card at hG
  change J < p at hJ
  have hcard : S.card=J := by simp [S, Nat.card_Icc]
  have hfull : 16*p ≤ J*G.card := by
    have H : 16*p+G.card-1 < (J+1)*G.card := (Nat.div_lt_iff_lt_mul hG).mp (Nat.lt_succ_self J)
    rw [Nat.add_mul, Nat.one_mul] at H
    omega
  have hp := (Fact.out : p.Prime).pos
  have hpos : 0 < J := by
    by_contra! e
    have ez : J=0 := by omega
    rw [ez,zero_mul] at hfull
    omega
  have hGle : G.card ≤ p := by simpa [ZMod.card] using Finset.card_le_univ G
  have ho : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; intro e
    have H := Nat.mul_le_mul (show J ≤ 2 by omega) (show G.card ≤ 2 by omega)
    omega
  have hfib (i : ℕ) (_hi : i ∈ S) : (S.filter (fun j => c j=c i)).card ≤ 4 := by
    let T := S.filter (fun j => c j=c i)
    have hinj : Set.InjOn (fun j : ℕ => (j : ZMod p)) (↑T : Set ℕ) := by
      intro j hj l hl he
      have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (show j ∈ T from hj)).1).2
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (show l ∈ T from hl)).1).2
      have hval := congrArg ZMod.val he
      simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt (h1.trans_lt hJ), Nat.mod_eq_of_lt (h2.trans_lt hJ)] using hval
    have hsub : T.image (fun j : ℕ => (j : ZMod p)) ⊆ Finset.univ.filter (fun x : ZMod p => (s*x^2)^2+a*(s*x^2)=c i) := by
      intro x hx; obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    exact (Finset.card_image_of_injOn hinj) ▸ (Finset.card_le_card hsub |>.trans (quarticFib s a _ hs))
  have hcnt (j : ℕ) (_ : j ∈ S) : ((targetCell p a s j).card : ℤ) = (G.card : ℤ)+∑ b ∈ G, quadraticChar (ZMod p) (b+c j) := by
    have hset : targetCell p a s j = Finset.univ.filter (fun u : ZMod p => s*u^2-c j ∈ G) := by ext u; simp only [targetCell,Finset.mem_filter,Finset.mem_univ,true_and,c,G,sub_sub]
    rw [hset]; exact fiberCard ho s hs hq G _
  obtain ⟨j,hj,hh⟩ := correlationHit S G c (fun j => (targetCell p a s j).card) (Finset.nonempty_Icc.mpr hpos) hfib (by simpa only [ZMod.card,hcard] using hfull) hcnt (shiftCorr ho)
  exact ⟨j,(Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2,hh⟩
end V7
