import Lemmas.BlockQuotient

theorem srAnchorForms {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {t : ℕ} (U : Fin t → Submodule F (Fin 4 → K)) (h : SRWeights F K U) {a b : Fin t} (hab : a ≠ b) : ∃ L : Fin (Fintype.card F + 1) → ((Fin 4 → K) →ₗ[K] K), (∀ p, ∃ x : U a, x ≠ 0 ∧ L p x = 0) ∧ (∀ p, ∃ x : U a, L p x ≠ 0) ∧ (∀ w ∈ Submodule.span K (U a : Set (Fin 4 → K)), w ≠ 0 → ∀ p r, L p w = 0 → L r w = 0 → p = r) := by
  classical
  let P := Projectivization F (U a)
  let _ : Fintype P := Fintype.ofFinite _
  have cp : Fintype.card P = Fintype.card F+1 := by
    rw [←Nat.card_eq_fintype_card, Projectivization.card_of_finrank F (U a) (h.1 a)]; simp [Finset.sum_range_succ,Nat.card_eq_fintype_card,add_comm]
  let g := (Fintype.equivFinOfCardEq cp).symm
  let W := Submodule.span K (U b : Set (Fin 4 → K))
  let Q := (Fin 4 → K) ⧸ W
  let i : {k // k ≠ b} := ⟨a,hab⟩
  let f := srQuotientMarkEmbedding U h hab.symm
  let s (p : Fin (Fintype.card F+1)) := f ⟨i,g p⟩
  have inj : Function.Injective s := by intro p r eq; have eq' := f.injective eq; exact g.injective (by simpa using eq')
  have get (p : Fin (Fintype.card F+1)) : ∃ l : Q →ₗ[K] K, ∀ v, l v = 0 ↔ v ∈ (s p).submodule := by
    let H := (s p).submodule
    have dim := H.finrank_quotient_add_finrank
    rw [Projectivization.finrank_submodule,srQuotientDim U h hab.symm] at dim
    let e : (Q ⧸ H) ≃ₗ[K] K := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_self]; exact Nat.succ.inj dim)
    exact ⟨e.toLinearMap.comp H.mkQ, fun v => (map_eq_zero_iff e e.injective).trans (Submodule.Quotient.mk_eq_zero H)⟩
  choose l hl using get
  let L (p : Fin (Fintype.card F+1)) := (l p).comp W.mkQ
  have nv (w : Fin 4 → K) (hw : w ∈ Submodule.span K (U a : Set (Fin 4 → K))) (nw : w ≠ 0) : W.mkQ w ≠ 0 := fun eq => nw ((Submodule.disjoint_def.mp (srSupportPair U h hab).2) w hw ((Submodule.Quotient.mk_eq_zero W).mp eq))
  have point (p : Fin (Fintype.card F+1)) : s p = Projectivization.mk K (W.mkQ ((g p).rep : Fin 4 → K)) (nv _ (Submodule.subset_span (g p).rep.property) (fun eq => (g p).rep_nonzero (Subtype.ext eq))) := rfl
  have ann (p : Fin (Fintype.card F+1)) : L p ((g p).rep : Fin 4 → K) = 0 := by apply (hl p _).2; rw [point,Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  have unique (w : Fin 4 → K) (hw : w ∈ Submodule.span K (U a : Set (Fin 4 → K))) (nw : w ≠ 0) (p r : Fin (Fintype.card F+1)) (hp : L p w = 0) (hr : L r w = 0) : p = r := by
    let z := Projectivization.mk K (W.mkQ w) (nv w hw nw)
    have he (j : Fin (Fintype.card F+1)) (hj : L j w = 0) : z.submodule = (s j).submodule := by
      apply Submodule.eq_of_le_of_finrank_le
      · rw [show z.submodule = K ∙ (W.mkQ w) from Projectivization.submodule_mk .., Submodule.span_singleton_le_iff_mem]; exact (hl j _).1 hj
      · simp only [Projectivization.finrank_submodule]; rfl
    exact inj (Projectivization.submodule_injective ((he p hp).symm.trans (he r hr)))
  refine ⟨L,fun p => ⟨(g p).rep,(g p).rep_nonzero,ann p⟩,?_,unique⟩
  intro p
  have H := Fintype.card_pos (α := F)
  have : Nontrivial (Fin (Fintype.card F+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  obtain ⟨r,nr⟩ := exists_ne p
  exact ⟨(g r).rep, fun eq => nr (unique _ (Submodule.subset_span (g r).rep.property) (fun ex => (g r).rep_nonzero (Subtype.ext ex)) r p (ann r) eq)⟩
