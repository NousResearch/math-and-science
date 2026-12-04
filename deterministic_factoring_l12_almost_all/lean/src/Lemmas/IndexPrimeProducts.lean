import Lemmas.IndexCIdentity
open Polynomial

theorem V7.indexPrimeProducts (p : ℕ) [Fact p.Prime] (hp : 3 < p) (F : Polynomial V7.R6) (C : Polynomial (Polynomial V7.R6)) (hF : V7.FProduct p F) (hC : V7.CProduct p C) : (-F).Monic ∧ ∃ f : V7.R6 →+* ZMod p, F.map f = -((Polynomial.X^p-Polynomial.X)^2) ∧ ∀ a b : ZMod p, V7.disc a b ≠ 0 → ∀ v : ZMod p, C.eval₂ (Polynomial.eval₂RingHom f (V7.jInv a b)) v = v^(p+1)-v*V7.w a b^p*V7.g a b*V7.hasse p a b^2 := by
  obtain ⟨f,h⟩ := V7.indexFIdentity p hp F hF
  refine ⟨(V7.indexProductMonic p hp F hF).2,f,h,?_⟩
  intro a b hd v
  let j := V7.jInv a b
  let e := eval₂RingHom (RingHom.id (ZMod p)) j
  have he : e.comp (Polynomial.mapRingHom f) = eval₂RingHom f j := by apply RingHom.ext;intro P;exact (P.eval₂_map f _ _).trans (by rw [RingHom.id_comp];rfl)
  have H := congrArg (fun P:Polynomial (Polynomial (ZMod p)) => P.eval₂ e v) (V7.indexCIdentity p hp C hC f)
  simp only [eval₂_map,he,eval₂_sub,eval₂_pow,eval₂_X,eval₂_mul,eval₂_C] at H
  have H' := V7.idxScalarPolynomialEval p hp (RingHom.id (ZMod p)) a b hd
  change e (V7.idxScalarPolynomial p) = _ at H'
  rw [H'] at H
  exact H.trans (by ring)
