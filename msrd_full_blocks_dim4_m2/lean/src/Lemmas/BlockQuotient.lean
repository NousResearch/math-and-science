import Lemmas.FullBlockSupports
section
variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {t : ℕ}
variable (U : Fin t → Submodule F (Fin 4 → K))

theorem srSupportPair (h : SRWeights F K U) {i j : Fin t} (hij : i ≠ j) : Module.finrank K ↥(Submodule.span K (U i : Set (Fin 4 → K))) = 2 ∧ Disjoint (Submodule.span K (U i : Set (Fin 4 → K))) (Submodule.span K (U j : Set (Fin 4 → K))) := by
  let W (k : Fin t) := Submodule.span K (U k : Set (Fin 4 → K))
  have hu (k : Fin t) : Module.finrank K (W k) ≤ 2 := (Submodule.finrank_span_le_finrank (K := K) (U k) .of_finite).trans_eq (h.1 k)
  have hsup : W i ⊔ W j = ⊤ := srTwoBlocks F K U h hij
  have d := Submodule.finrank_sup_add_finrank_inf_eq (W i) (W j)
  have e := (LinearEquiv.ofEq _ _ hsup).finrank_eq
  rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at e
  have ui := hu i
  have uj := hu j
  change Module.finrank K (W i) = 2 ∧ Disjoint (W i) (W j)
  exact ⟨by omega, disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega))⟩

/-- A proper space containing one block contains at most one mark of all other blocks together. -/
theorem srMarkedUnique (h : SRWeights F K U) (a : Fin t) (H : Submodule K (Fin 4 → K)) (hH : H ≠ ⊤) (h0 : U a ≤ H.restrictScalars F) (i j : {k : Fin t // k ≠ a}) (p : Projectivization F (U i)) (r : Projectivization F (U j)) (hp : (p.rep : Fin 4 → K) ∈ H) (hr : (r.rep : Fin 4 → K) ∈ H) : (⟨i,p⟩ : Σ k : {k : Fin t // k ≠ a}, Projectivization F (U k)) = ⟨j,r⟩ := by
  classical
  let E (k : Fin t) := U k ⊓ H.restrictScalars F
  let d (k : Fin t) := Module.finrank F (E k)
  have D : ∑ k, d k ≤ 3 := srProperWeights F K U h H hH
  have d0 : d a = 2 := (LinearEquiv.ofEq _ _ (inf_eq_left.mpr h0)).finrank_eq.trans (h.1 a)
  have pos (k : Fin t) (s : Projectivization F (U k)) (hs : (s.rep : Fin 4 → K) ∈ H) : 1 ≤ d k := by
    apply Submodule.one_le_finrank_iff.mpr
    apply (Submodule.ne_bot_iff _).mpr
    exact ⟨s.rep, ⟨s.rep.property,hs⟩, fun e => s.rep_nonzero (Subtype.ext e)⟩
  have dp := pos i p hp
  have dr := pos j r hr
  by_cases e : i = j
  · subst j
    have S := Finset.sum_le_univ_sum_of_nonneg (s := {a,(i : Fin t)}) (fun k : Fin t => Nat.zero_le (d k))
    simp [Ne.symm i.property,d0] at S
    have one : Module.finrank F (E i) = 1 := by change d i = 1; omega
    let x : E i := ⟨r.rep, r.rep.property, hr⟩
    let y : E i := ⟨p.rep, p.rep.property, hp⟩
    have hx : x ≠ 0 := fun eq => r.rep_nonzero (Subtype.ext (congrArg (fun z : E i => (z : Fin 4 → K)) eq))
    obtain ⟨c,hc⟩ := exists_smul_eq_of_finrank_eq_one one hx y
    have he : c • r.rep = p.rep := Subtype.ext (congrArg (fun z : E i => (z : Fin 4 → K)) hc)
    have hc0 : c ≠ 0 := by intro ec; subst c; exact p.rep_nonzero (by simpa using he.symm)
    have epr : p = r := by
      rw [← p.mk_rep, ← r.mk_rep]
      apply (Projectivization.mk_eq_mk_iff ..).mpr
      exact ⟨Units.mk0 c hc0, he⟩
    rw [epr]
  · have ne : (i : Fin t) ≠ j := fun e' => e (Subtype.ext e')
    have S := Finset.sum_le_univ_sum_of_nonneg (s := {a,(i : Fin t),(j : Fin t)}) (fun k : Fin t => Nat.zero_le (d k))
    simp [Ne.symm i.property, Ne.symm j.property, ne, d0] at S
    omega

theorem srQuotientDim (h : SRWeights F K U) {a b : Fin t} (hab : a ≠ b) : Module.finrank K ((Fin 4 → K) ⧸ Submodule.span K (U a : Set (Fin 4 → K))) = 2 := by
  have hh := (Submodule.span K (U a : Set (Fin 4 → K))).finrank_quotient_add_finrank
  rw [(srSupportPair U h hab).1, Module.finrank_pi, Fintype.card_fin] at hh
  omega

/-- Project the marks of every other block to the quotient by the support of a fixed block. -/
noncomputable def srQuotientMarkEmbedding (h : SRWeights F K U) {a b : Fin t} (hab : a ≠ b) : (Σ k : {k : Fin t // k ≠ a}, Projectivization F (U k)) ↪ Projectivization K ((Fin 4 → K) ⧸ Submodule.span K (U a : Set (Fin 4 → K))) := by
  classical
  let W := Submodule.span K (U a : Set (Fin 4 → K))
  let Q := (Fin 4 → K) ⧸ W
  let X := Σ k : {k : Fin t // k ≠ a}, Projectivization F (U k)
  let v (x : X) : Q := W.mkQ (x.2.rep : Fin 4 → K)
  have nv (x : X) : v x ≠ 0 := by
    intro eq
    have hw := (Submodule.Quotient.mk_eq_zero W).mp eq
    have hp := (srSupportPair U h x.1.property).2
    exact x.2.rep_nonzero (Subtype.ext ((Submodule.disjoint_def.mp hp) _ (Submodule.subset_span x.2.rep.property) hw))
  let f (x : X) := Projectivization.mk K (v x) (nv x)
  refine ⟨f, ?_⟩
  rintro ⟨i,p⟩ ⟨j,r⟩ e
  let L := (f ⟨i,p⟩).submodule
  have hl : L ≠ ⊤ := by
    intro et
    have hh := (LinearEquiv.ofEq _ _ et).finrank_eq
    rw [finrank_top, show Module.finrank K Q = 2 from srQuotientDim U h hab] at hh
    change Module.finrank K (f ⟨i,p⟩).submodule = 2 at hh
    rw [Projectivization.finrank_submodule] at hh
    contradiction
  let H := L.comap W.mkQ
  have hh : H ≠ ⊤ := fun et => hl ((Submodule.comap_injective_of_surjective W.mkQ_surjective) (et.trans (Submodule.comap_top _).symm))
  have hz : U a ≤ H.restrictScalars F := by
    intro x hx
    change Submodule.Quotient.mk x ∈ L
    rw [(Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span hx)]
    exact L.zero_mem
  have hm (x : X) : v x ∈ (f x).submodule := by
    change v x ∈ (Projectivization.mk K _ _).submodule
    rw [Projectivization.submodule_mk]
    exact Submodule.mem_span_singleton_self _
  exact srMarkedUnique U h a H hh hz i j p r (hm ⟨i,p⟩) (show v ⟨j,r⟩ ∈ (f ⟨i,p⟩).submodule by rw [e]; exact hm _)
end

theorem srPacking (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) {t : ℕ} (ht : 4 ≤ t) (U : Fin t → Submodule F (Fin 4 → K)) (h : SRWeights F K U) : (t-1)*(Fintype.card F+1) ≤ Fintype.card F ^2+1 := by
  classical
  let a : Fin t := ⟨0, by omega⟩
  let b : Fin t := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a,b]
  let f := srQuotientMarkEmbedding U h hab
  have count := Nat.card_le_card_of_injective f f.injective
  have cardP (k : Type) [Field k] [Fintype k] (V : Type) [AddCommGroup V] [Module k V] (d : Module.finrank k V = 2) : Nat.card (Projectivization k V) = Fintype.card k + 1 := by
    rw [Projectivization.card_of_finrank k V d]
    simp [Finset.sum_range_succ, Nat.card_eq_fintype_card, add_comm]
  have ci : Fintype.card {k : Fin t // k ≠ a} = t-1 := by
    rw [Fintype.card_subtype_compl fun k : Fin t => k = a]
    simp
  have cX : Nat.card (Σ k : {k : Fin t // k ≠ a}, Projectivization F (U k)) = (t-1)*(Fintype.card F+1) := by
    simp [Nat.card_sigma, fun i : {k : Fin t // k ≠ a} => cardP F (U i) (h.1 _), ci]
  have cK := Module.card_eq_pow_finrank (K := F) (V := K)
  rw [hd] at cK
  simpa only [cX,cardP K _ (srQuotientDim U h hab),cK] using count
