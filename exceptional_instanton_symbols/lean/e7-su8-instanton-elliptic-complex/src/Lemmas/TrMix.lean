import Lemmas.TrCert
import Lemmas.TrBridge
namespace E7Su8InstantonComplex
noncomputable section
private theorem nz (g : Fin 63) : trSc g ≠ 0 := by unfold trSc trPhase; split <;> norm_num [Complex.I_ne_zero]
private theorem miff (T : Submodule ℂ (CF 2)) : (∀ g, trMix splitForm g ∈ T) ↔ ∀ g, splitForm g ∈ T := by
  have p : ∀ g : Fin 63, 7 ≤ g.val → trPartner (trPartner g) = g := by decide
  constructor
  · intro hm g
    by_cases h : g.val<7
    · simpa [trMix,h] using hm g
    have hh := p g (by omega)
    by_cases h' : g.val<35
    · have hp : ¬(trPartner g).val<35 := by simp [trPartner,h']; omega
      have hp7 : ¬(trPartner g).val<7 := by omega
      have a := hm g; have b := hm (trPartner g)
      simp only [trMix,h,h',ite_false,ite_true] at a
      simp only [trMix,hp7,hp,ite_false,hh] at b
      have e (x y : CF 2) : (1/2:ℂ) • ((x-y)+(x+y)) = x := by module
      simpa only [e] using T.smul_mem (1/2:ℂ) (T.add_mem a b)
    · have hp : (trPartner g).val<35 := by simp [trPartner,h']; omega
      have hp7 : ¬(trPartner g).val<7 := by simp [trPartner,h']; omega
      have a := hm g; have b := hm (trPartner g)
      simp only [trMix,h,h',ite_false] at a
      simp only [trMix,hp7,hp,ite_false,ite_true,hh] at b
      have e (x y : CF 2) : (1/2:ℂ) • ((x+y)-(x-y)) = y := by module
      simpa only [e] using T.smul_mem (1/2:ℂ) (T.sub_mem a b)
  · intro H g; unfold trMix; split_ifs <;> first | exact H _ | exact T.sub_mem (H _) (H _) | exact T.add_mem (H _) (H _)
theorem trConcreteOfCheck (hc : ∀ g i j, trCheck g i j = true) : (trComplexify su8Subspace).map (trPull trSplitE 2).toLinearMap = C2a := by
  rw [su8Subspace,trComplexify_span,Submodule.map_span,←Set.range_comp,←Set.range_comp]
  change Submodule.span ℂ (Set.range trP) = Submodule.span ℂ (Set.range splitForm)
  have he (T : Submodule ℂ (CF 2)) : (Submodule.span ℂ (Set.range trP) ≤ T) ↔ (Submodule.span ℂ (Set.range splitForm) ≤ T) := by
    simp only [Submodule.span_le,Set.range_subset_iff,SetLike.mem_coe,trMixOfCheck hc,Submodule.smul_mem_iff _ (nz _)]
    exact miff T
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)
theorem trBaseOfCheck (hc : ∀ g i j, trCheck g i j = true) : TrBase := ⟨trSplitE,trConcreteOfCheck hc⟩
end
end E7Su8InstantonComplex
