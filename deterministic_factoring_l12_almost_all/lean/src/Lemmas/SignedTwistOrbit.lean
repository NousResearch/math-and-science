import Lemmas.TraceCoefficient
namespace V7
private theorem smTraceTwist {p : ℕ} [Fact p.Prime] (a b v : ZMod p) (hv : v ≠ 0) :
    traceZ p (v^2*a) (v^3*b) = quadraticChar (ZMod p) v * traceZ p a b := by
  classical
  unfold traceZ
  have he := Equiv.sum_comp (Equiv.mulLeft₀ v hv) (fun x => quadraticChar (ZMod p) (x^3+(v^2*a)*x+v^3*b))
  rw [← he]
  change -∑ x : ZMod p, quadraticChar (ZMod p) ((v*x)^3+v^2*a*(v*x)+v^3*b) = _
  have hf (x : ZMod p) : (v*x)^3+v^2*a*(v*x)+v^3*b = v^3*(x^3+a*x+b) := by ring
  simp_rw [hf, map_mul, map_pow, pow_succ (quadraticChar (ZMod p) v) 2, quadraticChar_sq_one hv, one_mul]
  rw [mul_neg, Finset.mul_sum]
private theorem smSigns {p : ℕ} [Fact p.Prime] (hp : 2 < p) (e : ℤ) (he : e^2 = 1) :
    2 * (((Finset.univ : Finset (ZMod p)).erase 0).filter (fun v => quadraticChar (ZMod p) v = e)).card = p-1 := by
  classical
  let D := (Finset.univ : Finset (ZMod p)).erase 0
  let c := quadraticChar (ZMod p)
  have hD : D.card = p-1 := by simp [D, ZMod.card]
  have hzero : (∑ v ∈ D, c v) = 0 := by
    have H := Finset.sum_erase_add Finset.univ (fun v => c v) (Finset.mem_univ (0 : ZMod p))
    have hsum : ∑ v, c v = 0 := quadraticChar_sum_zero (by rw [ZMod.ringChar_zmod_n]; omega)
    have hc : c 0 = 0 := by simp [c]
    simpa only [hc, add_zero, hsum, D] using H
  have hval (v) (hv : v ∈ D) : (if c v = e then (1:ℤ) else 0)*2 = 1 + e*c v := by
    have hvs := quadraticChar_sq_one (Finset.mem_erase.mp hv).1
    change c v ^ 2 = 1 at hvs
    by_cases h : c v = e
    · simp [h]; nlinarith
    · simp [h]; have hn : c v = -e := ((sq_eq_sq_iff_eq_or_eq_neg.mp (hvs.trans he.symm)).resolve_left h); rw [hn]; nlinarith
  have HH := Finset.sum_congr rfl hval
  simp only [← Finset.sum_mul, Finset.sum_boole, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hzero, mul_zero, add_zero, hD] at HH
  change 2 * (D.filter (fun v => c v = e)).card = p - 1
  omega

theorem signedTwistOrbit (p : ℕ) [Fact p.Prime] (hp : 2 < p) (a b : ZMod p) (ha : a ≠ 0) (hb : b ≠ 0) (hd : disc a b ≠ 0) : ∃ O : Finset (ZMod p × ZMod p), O.card = p-1 ∧ (∀ z ∈ O, z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ disc z.1 z.2 ≠ 0 ∧ jInv z.1 z.2 = jInv a b ∧ (traceZ p z.1 z.2)^2 = (traceZ p a b)^2) ∧ ∀ t : ℤ, (traceZ p a b = t ∨ traceZ p a b = -t) → ∃ U ⊆ O, 2 * U.card = p - 1 ∧ ∀ z ∈ U, traceZ p z.1 z.2 = t := by
  classical
  let D := (Finset.univ : Finset (ZMod p)).erase 0
  let f (v : ZMod p) := (v^2*a, v^3*b)
  have inj : Set.InjOn f (D : Set _) := by
    intro x hx y _ hxy
    have h2 : x^2 = y^2 := mul_right_cancel₀ ha (congrArg Prod.fst hxy)
    have h3 : x^3 = y^3 := mul_right_cancel₀ hb (congrArg Prod.snd hxy)
    apply mul_left_cancel₀ (pow_ne_zero 2 (Finset.mem_erase.mp hx).1)
    calc x^2*x = x^3 := by ring
         _ = y^2*y := by rw [h3]; ring
         _ = x^2*y := by rw [h2]
  refine ⟨D.image f, (Finset.card_image_of_injOn inj).trans (by simp [D, ZMod.card]), ?_, ?_⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
    have hv0 := (Finset.mem_erase.mp hv).1
    have dd : disc (v^2*a) (v^3*b) = v^6*disc a b := by unfold disc; ring
    change _ ∧ _ ∧ disc (v^2*a) (v^3*b) ≠ 0 ∧ _ ∧ _
    refine ⟨mul_ne_zero (pow_ne_zero _ hv0) ha, mul_ne_zero (pow_ne_zero _ hv0) hb, dd ▸ mul_ne_zero (pow_ne_zero _ hv0) hd, ?_, ?_⟩
    · change jInv (v^2*a) (v^3*b) = jInv a b
      unfold jInv
      rw [dd]; field_simp [hd, hv0]
    · change (traceZ p (v^2*a) (v^3*b))^2 = _
      rw [smTraceTwist a b v hv0, mul_pow, quadraticChar_sq_one hv0, one_mul]
  · intro t ht
    obtain ⟨e,he,het⟩ : ∃ e : ℤ, e^2 = 1 ∧ e * traceZ p a b = t := by
      rcases ht with h|h
      · exact ⟨1,by norm_num, by simp [h]⟩
      · exact ⟨-1,by norm_num, by simp [h]⟩
    let E := D.filter (fun v => quadraticChar (ZMod p) v = e)
    have hsub : E ⊆ D := Finset.filter_subset _ _
    refine ⟨E.image f, Finset.image_subset_image hsub, ?_, ?_⟩
    · rw [Finset.card_image_of_injOn (inj.mono hsub)]; exact smSigns hp e he
    · intro z hz; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hz
      exact (smTraceTwist a b v (Finset.mem_erase.mp (hsub hv)).1).trans (by rw [(Finset.mem_filter.mp hv).2]; exact het)
end V7
