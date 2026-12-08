import Lemmas.JordanBlockRank
namespace E6InstantonComplex
noncomputable section
lemma mulRep (A : Albert) (u : AC) : prodL A u = unpackA (jmul A (packA u)) := by change unpackA (jmul (packA u) A) = _; rw [jprod_comm]
private def derivL (B W : Albert) : AC →ₗ[ℝ] AC := (prodL (jmul B W)) - (prodL B).comp (prodL W)
private lemma derivL_apply (B W : Albert) (u : AC) : derivL B W u = unpackA (jderiv (packA u) B W) := by
  change unpackA (jmul (packA u) (jmul B W)) - prodL B (unpackA (jmul (packA u) W)) = _
  rw [mulRep]; rfl
private def derivCoeff (B W Y : Albert) : AC →ₗ[ℝ] ℝ := (innerL Y).comp (derivL B W)
private lemma derivCoeff_apply (B W Y : Albert) (u : AC) : derivCoeff B W Y u = jinner (jderiv (packA u) B W) Y := by change innerL Y (derivL B W u) = _; rw [derivL_apply]; rfl
def derivFormL (B : Albert) : AC →ₗ[ℝ] Form 2 where
  toFun u := f4DerivForm (packA u) B
  map_add' u v := by ext t; change jinner _ _ + jinner _ _ = (jinner _ _ + jinner _ _) + (jinner _ _ + jinner _ _); simp only [←derivCoeff_apply, map_add]; ring
  map_smul' r u := by ext t; change jinner _ _ + jinner _ _ = r * (jinner _ _ + jinner _ _); simp only [←derivCoeff_apply, map_smul, smul_eq_mul]; ring
lemma derivForm_swap (A B : Albert) : f4DerivForm A B = - f4DerivForm B A := by
  have d (W : Albert) : unpackA (jderiv A B W) = -unpackA (jderiv B A W) := by
    change unpackA (jmul A (jmul B W)) - unpackA (jmul B (jmul A W)) = -(unpackA (jmul B (jmul A W)) - unpackA (jmul A (jmul B W)))
    abel
  have hii (W Y : Albert) : jinner (jderiv A B W) Y = -jinner (jderiv B A W) Y := by change innerL Y (unpackA (jderiv A B W)) = _; rw [d,map_neg]; rfl
  ext t; change jinner _ _ + jinner _ _ = -(jinner _ _ + jinner _ _)
  rw [hii,hii]; ring
lemma singletons_spanA (u : AC) : ∃ c : Fin 27 → ℝ, u = ∑ i, c i • unpackA (basisA i) := by
  obtain ⟨c,hc⟩ := coord27_surj (packA u)
  refine ⟨c, ?_⟩
  have he : c = ∑ i, c i • (Pi.single i (1:ℝ) : Fin 27 → ℝ) := by ext j; simp [Pi.single_apply, Finset.sum_apply]
  calc u = coordL c := congrArg unpackA hc.symm
       _ = coordL (∑ i, c i • Pi.single i 1) := congrArg _ he
       _ = ∑ i, c i • unpackA (basisA i) := by rw [map_sum]; simp only [map_smul]; rfl

def finiteDerivBlock : Submodule ℝ (Form 2) := Submodule.span ℝ (Set.range (fun p : Fin 27 × Fin 27 => f4DerivForm (basisA p.1) (basisA p.2)))
theorem deriv_finite_span : derivBlock = finiteDerivBlock := by
  have extend (X : Albert) (h : ∀ i, f4DerivForm (basisA i) X ∈ finiteDerivBlock) (Y : Albert) : f4DerivForm Y X ∈ finiteDerivBlock := by
    obtain ⟨c,hc⟩ := singletons_spanA (unpackA Y)
    change derivFormL X (unpackA Y) ∈ finiteDerivBlock
    rw [hc,map_sum]
    apply finiteDerivBlock.sum_mem; intro i _; rw [map_smul]; exact finiteDerivBlock.smul_mem _ (h i)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro w ⟨A,B,rfl⟩
    apply extend B _ A
    intro i
    rw [derivForm_swap]; apply finiteDerivBlock.neg_mem
    apply extend _ _ B; intro j
    exact Submodule.subset_span ⟨(j,i),rfl⟩
  · apply Submodule.span_mono
    rintro w ⟨p,rfl⟩; exact ⟨_,_,rfl⟩
end
end E6InstantonComplex
