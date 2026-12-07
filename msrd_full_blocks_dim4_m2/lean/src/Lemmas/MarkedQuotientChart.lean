import Lemmas.TwoMissing
import Lemmas.HoleCoordinates

theorem srMarkedQuotientChart (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (U : Fin (Fintype.card F) → Submodule F (Fin 4 → K)) (h : SRWeights F K U) {a b : Fin (Fintype.card F)} (hab : a ≠ b) : ∃ D : (Fin 4 → K) →ₗ[K] K × K, D.ker = Submodule.span K (U a : Set (Fin 4 → K)) ∧ Function.Surjective D ∧ (∀ i : {k // k ≠ a}, ∀ x : U i, x ≠ 0 → (D x).1 ≠ 0 ∧ (D x).2 ≠ 0) ∧ (∀ z : K, z ≠ 0 → ∃ (i : {k // k ≠ a}) (x : U i), x ≠ 0 ∧ (D x).2 = z*(D x).1) := by
  classical
  let W := Submodule.span K (U a : Set (Fin 4 → K))
  let Q := (Fin 4 → K) ⧸ W
  let I := {k // k ≠ a}
  let f := srQuotientMarkEmbedding U h hab
  obtain ⟨E,he⟩ := srHoleCoordinates (srQuotientDim U h hab) f (srTwoMissing F K hd U h hab)
  let D := E.toLinearMap.comp W.mkQ
  have hn (i : I) (x : U i) (hx : x ≠ 0) : W.mkQ (x : Fin 4 → K) ≠ 0 := by
    intro eq
    apply hx; apply Subtype.ext
    exact (Submodule.disjoint_def.mp (srSupportPair U h i.property).2) _ (Submodule.subset_span x.property) ((Submodule.Quotient.mk_eq_zero W).mp eq)
  have heq (i : I) (p : Projectivization F (U i)) : f ⟨i,p⟩ = Projectivization.mk K (W.mkQ (p.rep : Fin 4 → K)) (hn i p.rep p.rep_nonzero) := rfl
  refine ⟨D, ?_, E.surjective.comp W.mkQ_surjective, ?_, ?_⟩
  · change D.ker = W
    ext v; change E (W.mkQ v) = 0 ↔ v ∈ W
    rw [map_eq_zero_iff E E.injective]; exact Submodule.Quotient.mk_eq_zero W
  · intro i x hx
    apply (he _ (hn i x hx)).2
    let p := Projectivization.mk F x hx
    refine ⟨⟨i,p⟩, (heq i p).trans ?_⟩
    obtain ⟨u,hu⟩ := Projectivization.exists_smul_eq_mk_rep F x hx
    apply (Projectivization.mk_eq_mk_iff' ..).2
    refine ⟨algebraMap F K (u:F), ?_⟩
    rw [←map_smul]; apply congrArg W.mkQ
    rw [algebraMap_smul]
    exact congrArg (fun y : U i => (y : Fin 4 → K)) hu
  · intro z hz
    let w : Q := E.symm (1,z)
    have ew : E w = (1,z) := E.apply_symm_apply _
    have nw : w ≠ 0 := by intro eq; rw [eq,map_zero] at ew; simpa using congrArg Prod.fst ew
    obtain ⟨⟨i,p⟩,hep⟩ := (he w nw).1 (by simp [ew,hz])
    rw [heq] at hep
    obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' ..).1 hep
    refine ⟨i,p.rep,p.rep_nonzero,?_⟩
    change (E (W.mkQ (p.rep : Fin 4 → K))).2 = z*(E (W.mkQ (p.rep : Fin 4 → K))).1
    rw [←hc,E.map_smul,ew]; simp [mul_comm]
