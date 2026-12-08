import Lemmas.BDIGramIntersection
namespace CartanClassicalInstantonSymbols
theorem bdiFromRank (q : ℕ) (hq : 3 ≤ q) (ξ : Fin 2 × Fin q → ℝ) (hξ : ξ ≠ 0) : HasIndepH2Cocycles (K_BDI2 q) ξ (Nat.choose (q+1) 2 - 2) := by
  classical
  let N := I2 (K_BDI2 q) ⊔ LinearMap.range (wedge1 (k := 1) ξ)
  let F := N.mkQ.comp (bdiMixed q)
  have hk : Module.finrank ℝ F.ker ≤ 2 := bdi_kernel_bound q hq ξ hξ
  have hdim := F.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Sym2.card, Fintype.card_fin] at hdim
  have hn : (q+1).choose 2 - 2 ≤ Module.finrank ℝ F.range := by omega
  let b := Module.finBasis ℝ F.range
  let v := b ∘ Fin.castLE hn
  have hv : LinearIndependent ℝ v := b.linearIndependent.comp _ (Fin.castLE_injective hn)
  choose a ha using fun i => (v i).property
  refine ⟨fun i => bdiMixed q (a i), fun i => bdi_mixed_cycles q ξ _, ?_⟩
  intro c hc
  have he : N.mkQ (∑ i, c i • bdiMixed q (a i)) = 0 := (Submodule.Quotient.mk_eq_zero N).mpr hc
  rw [map_sum] at he
  simp only [map_smul] at he
  have he' : ∑ i, c i • v i = 0 := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, ← ha, F, LinearMap.comp_apply] using he
  exact funext (Fintype.linearIndependent_iff.mp hv c he')
end CartanClassicalInstantonSymbols
