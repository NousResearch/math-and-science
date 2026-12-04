import Lemmas.CuspTruncatedNorm
open Polynomial
namespace V7
noncomputable section
theorem cuspPolynomialNorm {R : Type} [CommRing R] (p : ℕ) (hp : 0 < p) (q d w : R) (B : Polynomial R) : ∃ N : Polynomial R, ∀ (φ : R →+* ℂ) (ζ t : ℂ), IsPrimitiveRoot ζ p → t ≠ 0 → φ q = t^p → N.map φ = ∏ i : Fin p, (C (φ d) * X - C (φ w * B.eval₂ φ (ζ^i.val*t))) := by
  let P : (R[X])[X] := C (C d * X) - C (C w) * B.map C
  obtain ⟨N,hN⟩ := cuspTruncatedNorm (K:=ℂ) p hp P
  refine ⟨N.eval (C q), ?_⟩
  intro φ ζ t hζ ht hq
  apply Polynomial.funext; intro v
  have h := hN φ v ζ t hζ ht
  rw [eval_map]; change (eval₂RingHom φ v) (N.eval (C q)) = _
  rw [← eval₂_at_apply (eval₂RingHom φ v) (C q)]
  rw [show (eval₂RingHom φ v) (C q) = t^p by simpa using hq,h,eval_prod]
  apply Finset.prod_congr rfl; intro i _
  simp [P,eval₂_map]
end
end V7
