import Lemmas.CuspProductAssembly
open Polynomial
namespace V7
noncomputable section
private lemma scaledRootFactor {K : Type*} [Field K] (p : ℕ) (hp : 0 < p) (ζ t : K) (hζ : IsPrimitiveRoot ζ p) (ht : t≠0) : (X^p-C (t^p) : Polynomial K) = ∏ i : Fin p, (X-C (ζ^i.val*t)) := by
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)) (monic_X_pow_sub_C _ hp.ne')
  · apply Finset.prod_dvd_of_coprime
    · intro i _ j _ hij; apply isCoprime_X_sub_C_of_isUnit_sub; apply isUnit_iff_ne_zero.mpr; apply sub_ne_zero.mpr; intro he
      exact hij (Fin.ext (hζ.pow_inj i.isLt j.isLt (mul_right_cancel₀ ht he)))
    · intro i _; apply dvd_iff_isRoot.mpr
      simp only [IsRoot,eval_sub,eval_pow,eval_X,eval_C,mul_pow,←pow_mul]
      rw [Nat.mul_comm i.val p,pow_mul,hζ.pow_eq_one]; simp
  · rw [natDegree_X_pow_sub_C,natDegree_finsetProd_X_sub_C_eq_card]; simp
/-- The rotated finite branch products descend to a polynomial over the original ring, uniformly in the second variable and under arbitrary specialization. -/
theorem cuspTruncatedNorm {R K : Type*} [CommRing R] [Field K] (p : ℕ) (hp : 0<p) (P : Polynomial (Polynomial R)) : ∃ N : Polynomial (Polynomial R), ∀ (f : R →+* K) (v ζ t : K), IsPrimitiveRoot ζ p → t ≠ 0 → N.eval₂ (eval₂RingHom f v) (t^p) = ∏ i : Fin p, P.eval₂ (eval₂RingHom f v) (ζ^i.val*t) := by
  let A : Polynomial (Polynomial (Polynomial R)) := X^p-C X
  let B : Polynomial (Polynomial (Polynomial R)) := P.map C
  refine ⟨A.resultant B p P.natDegree, ?_⟩
  intro f v ζ t hζ ht
  let φ := eval₂RingHom (eval₂RingHom f v) (t^p)
  change φ (A.resultant B p P.natDegree) = _
  rw [←resultant_map_map]
  have hA : A.map φ = (X^p-C (t^p)) := by simp [A,φ]
  have hB : B.map φ = P.map (eval₂RingHom f v) := by
    rw [show B = P.map C from rfl, map_map]; congr 1; ext <;> simp [φ]
  rw [hA,hB,scaledRootFactor p hp ζ t hζ ht]
  have hg : (P.map (eval₂RingHom f v)).natDegree ≤ P.natDegree := natDegree_map_le
  let L : Fin p → Polynomial K := fun i => X-C (ζ^i.val*t)
  have hL : (∏ i : Fin p,L i).natDegree = p := by dsimp [L]; rw [natDegree_finsetProd_X_sub_C_eq_card];simp
  have hlead : ∏ i : Fin p, (L i).leadingCoeff ≠ 0 := by simp only [L,leadingCoeff_X_sub_C, Finset.prod_const_one]; exact one_ne_zero
  have hres := resultant_prod_left Finset.univ L _ P.natDegree hlead hg
  rw [hL] at hres
  simpa only [L,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hg,eval_map] using hres
end
end V7
