import Lemmas.BlockQuotient

theorem srSupportSections {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {t : ℕ} (U : Fin t → Submodule F (Fin 4 → K)) (h : SRWeights F K U) (a : Fin t) (D : (Fin 4 → K) →ₗ[K] K × K) (ker : D.ker = Submodule.span K (U a : Set (Fin 4 → K))) : ∃ S : {k // k ≠ a} → (K × K →ₗ[K] (Fin 4 → K)), (∀ i v, D (S i v) = v) ∧ (∀ i : {k // k ≠ a}, ∀ x, x ∈ Submodule.span K (U i : Set (Fin 4 → K)) → S i (D x) = x) ∧ (∀ i j, i ≠ j → ∀ v, v ≠ 0 → S i v - S j v ≠ 0) := by
  let I := {k // k ≠ a}
  let W (k : Fin t) := Submodule.span K (U k : Set (Fin 4 → K))
  let L (i : I) := D.comp (W i).subtype
  have inj (i : I) : Function.Injective (L i) := LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun x hx => by
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp (srSupportPair U h i.property).2) _ x.property (ker ▸ (show (x : Fin 4 → K) ∈ D.ker from hx))
  have dim (i : I) : Module.finrank K (W i) = Module.finrank K (K × K) := by rw [(srSupportPair U h i.property).1, Module.finrank_prod,Module.finrank_self]
  let E (i : I) := LinearEquiv.ofBijective (L i) ⟨inj i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim i)).1 (inj i)⟩
  let S (i : I) := (W i).subtype.comp (E i).symm.toLinearMap
  have sec (i : I) (v : K × K) : D (S i v) = v := (E i).apply_symm_apply v
  refine ⟨S,sec,?_,?_⟩
  · intro i x hx; exact congrArg (fun y : W i => (y : Fin 4 → K)) ((E i).symm_apply_apply ⟨x,hx⟩)
  · intro i j ne v nv e
    have eq := sub_eq_zero.mp e
    have iz := (Submodule.disjoint_def.mp (srSupportPair U h (show (i : Fin t) ≠ j from fun hh => ne (Subtype.ext hh))).2) (S i v) ((E i).symm v).property (eq ▸ ((E j).symm v).property)
    exact nv ((sec i v).symm.trans (by simp [iz]))
