import Lemmas.MarkedTranslate
namespace V7
private theorem scaledCard {p : ℕ} [Fact p.Prime] (a k : ZMod p) (hk : k≠0) (hs : IsSquare k) : (fiber p a).card ≤ (fiber p (k*a)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun b => k^2*b)
  · intro b hb
    obtain ⟨hb0,hdisc,h,hh,hm⟩ := (Finset.mem_filter.mp (show b ∈ Finset.univ.filter _ from hb)).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,mul_ne_zero (pow_ne_zero _ hk) hb0,?_,h,hh,?_⟩
    · have eq : (k*a)^2-4*(k^2*b)=k^2*(a^2-4*b) := by ring
      rw [eq]; intro H
      have HH := H.div (IsSquare.sq k)
      rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hk)] at HH; exact hdisc HH
    · have eq := Equiv.sum_comp (Equiv.mulLeft₀ k hk) (fun x : ZMod p => quadraticChar (ZMod p) (x*(x^2+(k*a)*x+k^2*b)))
      change (∑ x : ZMod p, quadraticChar (ZMod p) ((k*x)*((k*x)^2+(k*a)*(k*x)+k^2*b))) = _ at eq
      have e (x : ZMod p) : (k*x)*((k*x)^2+(k*a)*(k*x)+k^2*b) = k^3*(x*(x^2+a*x+b)) := by ring
      simp_rw [e,map_mul,map_pow,(quadraticChar_one_iff_isSquare hk).mpr hs,one_pow,one_mul] at eq
      unfold markedOrder at hm ⊢;simp only [map_mul] at hm ⊢;rw [←eq];exact hm
  · intro x _ y _ h;exact mul_left_cancel₀ (pow_ne_zero _ hk) h

theorem markedOrbitMax {p : ℕ} [Fact p.Prime] (v : ZMod p) (hv : ¬IsSquare v) (a : ZMod p) (ha : a≠0) : (fiber p a).card ≤ max (fiber p 1).card (fiber p v).card := by
  classical
  by_cases hs : IsSquare a
  · have H := scaledCard a a⁻¹ (inv_ne_zero ha) hs.inv
    rw [inv_mul_cancel₀ ha] at H;exact H.trans (le_max_left _ _)
  · have hv0 : v≠0 := by rintro rfl;exact hv IsSquare.zero
    have H := congrArg (quadraticChar (ZMod p)) (div_mul_cancel₀ v ha)
    rw [map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hs,quadraticChar_neg_one_iff_not_isSquare.mpr hv] at H
    have hq : IsSquare (v/a) := (quadraticChar_one_iff_isSquare (div_ne_zero hv0 ha)).mp (by linarith)
    have e := scaledCard a (v/a) (div_ne_zero hv0 ha) hq
    rw [div_mul_cancel₀ v ha] at e; exact e.trans (le_max_right _ _)
end V7
