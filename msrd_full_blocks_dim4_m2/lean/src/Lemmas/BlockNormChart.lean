import Lemmas.MarkedQuotientChart
import Lemmas.NormalizeSlopes

/-- The non-anchor blocks are enumerated by their exact norm fibers in one common quotient. -/
theorem srBlockNormChart (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (U : Fin (Fintype.card F) → Submodule F (Fin 4 → K)) (h : SRWeights F K U) {a b : Fin (Fintype.card F)} (hab : a ≠ b) : ∃ (D : (Fin 4 → K) →ₗ[K] K × K) (e : {k // k ≠ a} ≃ Fˣ) (c : {k // k ≠ a} → K), D.ker = Submodule.span K (U a : Set (Fin 4 → K)) ∧ Function.Surjective D ∧ (∀ i : {k // k ≠ a}, ∀ x : U i, x ≠ 0 → (D x).1 ≠ 0) ∧ (∀ i : {k // k ≠ a}, ∀ x : U i, (D x).2 = c i * (D x).1^(Fintype.card F)) ∧ (∀ i, algebraMap F K (e i : F) = (c i)^(Fintype.card F+1)) ∧ (∀ i z, z^(Fintype.card F+1) = algebraMap F K (e i : F) ↔ ∃ x : U i, x ≠ 0 ∧ (D x).2 = z*(D x).1) := by
  classical
  let I := {k // k ≠ a}
  obtain ⟨D,ker,sur,hn,cover⟩ := srMarkedQuotientChart F K hd U h hab
  let T (i : I) := (D.restrictScalars F).comp (U i).subtype
  let L (i : I) := (LinearMap.fst F K K).comp (T i)
  have inj (i : I) : Function.Injective (L i) := LinearMap.ker_eq_bot.1 <| LinearMap.ker_eq_bot'.2 fun x hx => by
    by_contra nx; exact (hn i x nx).1 hx
  let E (i : I) := LinearEquiv.ofBijective (L i) ⟨inj i, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ((h.1 i).trans hd.symm)).1 (inj i)⟩
  let f (i : I) := (LinearMap.snd F K K).comp ((T i).comp (E i).symm.toLinearMap)
  have ev (i : I) (x : U i) : f i ((E i) x) = (D x).2 := by change (D ((E i).symm ((E i) x) : U i)).2 = _; rw [LinearEquiv.symm_apply_apply]
  have perm (i : I) (x : K) (hx : x ≠ 0) : f i x ≠ 0 := by
    obtain ⟨u,rfl⟩ := (E i).surjective x
    rw [ev]; apply (hn i u _).2; exact fun eq => hx (by simp [eq])
  have cov (z : K) (hz : z ≠ 0) : ∃ i x, x ≠ 0 ∧ f i x = z*x := by
    obtain ⟨i,u,nu,eq⟩ := cover z hz
    exact ⟨i,E i u,(hn i u nu).1,(ev i u).trans eq⟩
  have card : Fintype.card I = Fintype.card F-1 := by
    change Fintype.card {k : Fin (Fintype.card F) // ¬ k = a} = _; rw [Fintype.card_subtype_compl]; simp
  obtain ⟨e,c,graph,rad,fib⟩ := srNormalizeSlopes F K I hd card f perm cov
  refine ⟨D,e,c,ker,sur,fun i x nx => (hn i x nx).1,fun i x => (ev i x).symm.trans (graph i _),rad,fun i z => ?_⟩
  rw [fib]
  constructor
  · rintro ⟨y,ny,eq⟩; obtain ⟨x,rfl⟩ := (E i).surjective y
    exact ⟨x,fun ex => ny (by simp [ex]), (ev i x).symm.trans eq⟩
  · rintro ⟨x,nx,eq⟩; exact ⟨E i x,(hn i x nx).1,(ev i x).trans eq⟩
