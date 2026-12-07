import Mathlib
namespace MSRDFullBlocksDim4
def hyperplaneInter {F K : Type*} [Field F] [Field K] [Algebra F K] (U : Submodule F (Fin 4 → K)) (v : Fin 4 → K) : Submodule F (Fin 4 → K) where
  carrier := {u | u ∈ U ∧ dotProduct v u = 0}
  add_mem' {x y} hx hy := ⟨U.add_mem hx.1 hy.1, by simp [dotProduct_add, hx.2, hy.2]⟩
  zero_mem' := ⟨U.zero_mem, by simp⟩
  smul_mem' c {x} hx := ⟨U.smul_mem c hx.1, by rw [dotProduct_smul, hx.2, smul_zero]⟩
end MSRDFullBlocksDim4
def SRWeights (F K : Type) [Field F] [Field K] [Algebra F K] {t : ℕ} (U : Fin t → Submodule F (Fin 4 → K)) : Prop := (∀ i, Module.finrank F (U i) = 2) ∧ (∀ v : Fin 4 → K, v ≠ 0 → (∑ i, Module.finrank F (MSRDFullBlocksDim4.hyperplaneInter (U i) v)) ≤ 3)

theorem srProperWeights (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {t : ℕ} (U : Fin t → Submodule F (Fin 4 → K)) (h : SRWeights F K U) (W : Submodule K (Fin 4 → K)) (hW : W ≠ ⊤) : (∑ k, Module.finrank F ↥(U k ⊓ W.restrictScalars F)) ≤ 3 := by
  classical
  obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (fun e => hW (Submodule.dualAnnihilator_eq_bot_iff.mp e))
  let v : Fin 4 → K := fun r => f (Pi.basisFun K (Fin 4) r)
  have he (x : Fin 4 → K) : dotProduct v x = f x := by
    conv_rhs => rw [← (Pi.basisFun K (Fin 4)).sum_repr x]
    simp [dotProduct, v, mul_comm]
  have hv : v ≠ 0 := by
    intro eq
    apply hf0
    apply LinearMap.ext
    intro x
    rw [← he x, eq]
    simp
  refine le_trans (Finset.sum_le_sum fun k _ => Submodule.finrank_mono ?_) (h.2 v hv)
  intro x hx
  exact ⟨hx.1, (he x).trans ((Submodule.mem_dualAnnihilator f).mp hf x hx.2)⟩

theorem srTwoBlocks (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] {t : ℕ} (U : Fin t → Submodule F (Fin 4 → K)) (h : SRWeights F K U) {i j : Fin t} (hij : i ≠ j) : Submodule.span K (U i : Set (Fin 4 → K)) ⊔ Submodule.span K (U j : Set (Fin 4 → K)) = ⊤ := by
  classical
  let W := Submodule.span K (U i : Set (Fin 4 → K)) ⊔ Submodule.span K (U j : Set (Fin 4 → K))
  by_contra hn
  have H := srProperWeights F K U h W hn
  let n (k : Fin t) := Module.finrank F ↥(U k ⊓ W.restrictScalars F)
  have hk (k : Fin t) (hk : Submodule.span K (U k : Set (Fin 4 → K)) ≤ W) : n k = 2 := by
    have hl : U k ≤ W.restrictScalars F := fun _ hx => hk (Submodule.subset_span hx)
    exact (LinearEquiv.ofEq _ _ (inf_eq_left.mpr hl)).finrank_eq.trans (h.1 k)
  have S := Finset.sum_le_univ_sum_of_nonneg (s := {i,j}) (fun k : Fin t => Nat.zero_le (n k))
  simp [hij, hk i le_sup_left, hk j le_sup_right] at S
  exact (by omega : ¬ (4 ≤ 3)) (S.trans H)
