import Mathlib

private theorem srAxesBasis {K V : Type} [Field K] [AddCommGroup V] [Module K V] (d : Module.finrank K V = 2) (p r : Projectivization K V) (ne : p ≠ r) : ∃ E : V ≃ₗ[K] K × K, E p.rep = (1,0) ∧ E r.rep = (0,1) := by
  have li : LinearIndependent K ![p.rep, r.rep] := by
    apply (LinearIndependent.pair_iff' p.rep_nonzero).2
    intro c hc
    apply ne
    rw [← p.mk_rep, ← r.mk_rep, eq_comm]
    exact (Projectivization.mk_eq_mk_iff' ..).2 ⟨c,hc⟩
  have dim : Fintype.card (Fin 2) = Module.finrank K V := by simp [d]
  let B := basisOfLinearIndependentOfCardEqFinrank li dim
  have hb : ⇑B = ![p.rep,r.rep] := coe_basisOfLinearIndependentOfCardEqFinrank li dim
  let E := B.equivFun.trans (LinearEquiv.finTwoArrow K K)
  have h0 : B 0 = p.rep := congrFun hb 0
  have h1 : B 1 = r.rep := congrFun hb 1
  refine ⟨E, ?_, ?_⟩
  · rw [← h0]; ext <;> simp [E,LinearEquiv.finTwoArrow_apply]
  · rw [← h1]; ext <;> simp [E,LinearEquiv.finTwoArrow_apply]

private theorem srAxisTest {K V : Type} [Field K] [AddCommGroup V] [Module K V] (E : V ≃ₗ[K] K × K) (p r : Projectivization K V) (hp : E p.rep=(1,0)) (hr : E r.rep=(0,1)) (w : V) (hw : w≠0) : (E w).1 ≠ 0 ∧ (E w).2 ≠ 0 ↔ Projectivization.mk K w hw ∉ ({p,r} : Set _) := by
  have line (s : Projectivization K V) : Projectivization.mk K w hw = s ↔ ∃ c : K, c • s.rep = w := by
    conv_lhs => rhs; rw [← s.mk_rep]
    exact Projectivization.mk_eq_mk_iff' ..
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  constructor
  · rintro ⟨hx,hy⟩
    constructor
    · rintro eq; obtain ⟨c,hc⟩ := (line p).1 eq
      exact hy (by rw [←hc, E.map_smul, hp]; simp)
    · rintro eq; obtain ⟨c,hc⟩ := (line r).1 eq
      exact hx (by rw [←hc, E.map_smul, hr]; simp)
  · rintro ⟨np,nr⟩
    constructor
    · intro hx; apply nr; apply (line r).2; use (E w).2; apply E.injective; rw [E.map_smul, hr]; ext <;> simp [hx]
    · intro hy; apply np; apply (line p).2; use (E w).1; apply E.injective; rw [E.map_smul, hp]; ext <;> simp [hy]

theorem srHoleCoordinates {K V X : Type} [Field K] [AddCommGroup V] [Module K V] (d : Module.finrank K V = 2) (f : X → Projectivization K V) (holes : ∃ p r, p ≠ r ∧ (Set.range f)ᶜ = {p,r}) : ∃ E : V ≃ₗ[K] K × K, ∀ w : V, ∀ hw : w ≠ 0, (E w).1 ≠ 0 ∧ (E w).2 ≠ 0 ↔ Projectivization.mk K w hw ∈ Set.range f := by
  obtain ⟨p,r,ne,cover⟩ := holes
  obtain ⟨E,hp,hr⟩ := srAxesBasis d p r ne
  refine ⟨E,fun w hw => ?_⟩
  rw [srAxisTest E p r hp hr w hw, ←cover, Set.notMem_compl_iff]
