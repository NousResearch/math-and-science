import Mathlib

theorem srFactorLinear {F V T W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup T] [Module F T] [AddCommGroup W] [Module F W] (X : V →ₗ[F] T) (Z : V →ₗ[F] W) (h : X.ker ≤ Z.ker) : ∃ f : T →ₗ[F] W, ∀ u, f (X u) = Z u := by
  obtain ⟨g,hg⟩ := X.range.subtype.exists_leftInverse_of_injective X.range.ker_subtype
  let R := X.ker.liftQ Z h
  refine ⟨R ∘ₗ X.quotKerEquivRange.symm.toLinearMap ∘ₗ g, fun u => ?_⟩
  let a : X.range := ⟨X u, ⟨u,rfl⟩⟩
  have eg : g (X u)=a := LinearMap.congr_fun hg a
  change R (X.quotKerEquivRange.symm (g (X u))) = Z u
  rw [eg,X.quotKerEquivRange_symm_apply_image u a.property]; rfl

theorem srNullGraph {F K V : Type} [Field F] [Field K] [Algebra F K] [Module.Finite F K] [AddCommGroup V] [Module F V] (X Y : V →ₗ[F] (Fin 3 → F)) (Z : V →ₗ[F] K) (H : ∀ u, dotProduct (X u) (Y u) = Algebra.norm F (Z u)) : (∃ f : (Fin 3 → F) →ₗ[F] K, ∀ u, f (X u) = Z u) ∧ (Function.Surjective X → ∃ g : (Fin 3 → F) →ₗ[F] (Fin 3 → F), ∀ u, g (X u)=Y u) := by
  have kerZ : X.ker ≤ Z.ker := by
    intro u hu
    change X u=0 at hu
    change Z u=0
    simpa [hu] using (H u).symm
  refine ⟨srFactorLinear X Z kerZ,fun sur => srFactorLinear X Y ?_⟩
  intro u hu
  have xu : X u=0 := hu
  have zu : Z u=0 := kerZ hu
  change Y u=0
  ext j
  obtain ⟨v,hv⟩ := sur (Pi.single j 1)
  have B := H (u+v)
  rw [map_add,map_add,map_add,xu,zu,zero_add,zero_add,dotProduct_add,H v,hv,single_dotProduct,one_mul] at B
  simpa using B
