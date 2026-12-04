import Lemmas.CuspProductHolomorphic
open UpperHalfPlane ModularForm
open scoped ModularForm Manifold MatrixGroups
namespace V7
noncomputable section
def cuspSLInvariant (H : ℍ → ℂ) : Prop := ∀ (γ : SL(2,ℤ)) (z:ℍ), H (γ • z) = H z
def cuspIntegralExpansion (H : ℍ → ℂ) : Prop := ∃ (n : ℕ) (c : ℕ → R6), ∀ z : ℍ, HasSum (fun k => rc (c k) * Function.Periodic.qParam 1 z ^ k) (H z * discriminant z ^ n)
private lemma evalCuspRoots (p : ℕ) (z V : ℂ) : ∑ k ∈ Finset.range (p+2), (cuspRootPolynomial p z).coeff k * V^k = ∏ i : Fin (p+1), (V-cuspRoot p i z) := by
  let P := cuspRootPolynomial p z
  have hd : P.natDegree = p+1 := by dsimp [P,cuspRootPolynomial]; rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]; simp
  have h := congrArg (Polynomial.eval V) (P.as_sum_range_C_mul_X_pow' (n:=p+2) (by omega))
  simpa only [P,cuspRootPolynomial,Polynomial.eval_finsetSum,Polynomial.eval_prod,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_sub] using h.symm
/-- The diagonal and coefficientwise descent combine into a single polynomial valid at every V. -/
theorem cuspProductAssembly (p : ℕ) (hp : 0 < p) (hdi : cuspSLInvariant (fun z => cuspDiagonal p z)) (hde : cuspIntegralExpansion (fun z => cuspDiagonal p z)) (hci : ∀ k : ℕ, cuspSLInvariant (fun z => (cuspRootPolynomial p z).coeff k)) (hce : ∀ k : ℕ, cuspIntegralExpansion (fun z => (cuspRootPolynomial p z).coeff k)) : ∃ (F : Polynomial R6) (C : Polynomial (Polynomial R6)), (∀ z : ℂ, 0 < z.im → F.eval₂ rc (jp z) = cuspDiagonal p z) ∧ (∀ z : ℂ, 0 < z.im → ∀ V : ℂ, C.eval₂ (Polynomial.eval₂RingHom rc (jp z)) V = ∏ i : Fin (p+1), (V-cuspRoot p i z)) := by
  classical
  obtain ⟨hF,hC⟩ := cuspProductHolomorphic p hp
  obtain ⟨n,c,hc⟩ := hde
  obtain ⟨F,hF'⟩ := cuspWeightZero n _ hF hdi c hc
  have hcp (k : ℕ) : ∃ P : Polynomial R6, ∀ z : ℍ, P.eval₂ rc (jp z) = (cuspRootPolynomial p z).coeff k := by
    obtain ⟨m,d,hd⟩ := hce k
    exact cuspWeightZero m _ (hC k) (hci k) d hd
  choose Q hQ using hcp
  refine ⟨F,∑ k ∈ Finset.range (p+2), Polynomial.C (Q k) * Polynomial.X^k, fun z hz => hF' ⟨z,hz⟩, ?_⟩
  intro z hz V
  rw [←evalCuspRoots]
  simp only [Polynomial.eval₂_finsetSum,Polynomial.eval₂_mul,Polynomial.eval₂_C,Polynomial.eval₂_pow,Polynomial.eval₂_X]
  apply Finset.sum_congr rfl; intro k _
  exact congrArg (· * V ^ k) (hQ k ⟨z,hz⟩)
end
end V7
