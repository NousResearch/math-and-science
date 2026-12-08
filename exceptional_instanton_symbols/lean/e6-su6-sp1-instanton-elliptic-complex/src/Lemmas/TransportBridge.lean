import Lemmas.TransportIdeal
import Lemmas.TransportMix
import Lemmas.TransportPullRank
namespace E6Su6Sp1InstantonComplex
noncomputable section
private theorem fullRange : su6sp1Subspace = Submodule.span ℝ (Set.range trForm) := by
  rw [su6sp1Subspace,su6Subspace,←Submodule.span_union]; congr 1; ext v; constructor
  · rintro (⟨g,rfl⟩|⟨g,rfl⟩); exact ⟨Fin.castAdd 3 g,Fin.append_left ..⟩; exact ⟨Fin.natAdd 35 g,Fin.append_right ..⟩
  · rintro ⟨g,rfl⟩; induction g using Fin.addCases (m:=35) (n:=3) with
    | left g => exact Or.inl ⟨g,(Fin.append_left ..).symm⟩
    | right g => exact Or.inr ⟨g,(Fin.append_right ..).symm⟩
private theorem map_span {I : Type*} (f : I → Form 2) : (coordComplexify (Submodule.span ℝ (Set.range f))).map (cpull splitE 2).toLinearMap = Submodule.span ℂ (Set.range (fun i => cpull splitE 2 (scalarCast (f i)))) := by rw [coordComplexify_span,Submodule.map_span,←Set.range_comp,←Set.range_comp]; rfl
theorem trBaseFull (hc : ∀ (g : Fin 38) i j, trOK g i j = true) : (coordComplexify su6sp1Subspace).map (cpull splitE 2).toLinearMap = C2a := by rw [fullRange,map_span]; exact trSpan_full hc
theorem trBaseSu (hc : ∀ (g : Fin 38) i j, trOK g i j = true) : (coordComplexify su6Subspace).map (cpull splitE 2).toLinearMap = C2s := by
  rw [su6Subspace,map_span,←trSpan_su hc]; congr 2; funext i; change cpull splitE 2 (scalarCast (su6Form i)) = cpull splitE 2 (scalarCast (trForm (Fin.castAdd 3 i))); rw [trForm,Fin.append_left]
theorem trW3 (hc : ∀ (g : Fin 38) i j, trOK g i j = true) : (coordComplexify W3).map (cpull splitE 3).toLinearMap = C3a := by rw [W3,coordComplexify_succ,cpull_succ,trBaseFull hc]; rfl
theorem trW3Su (hc : ∀ (g : Fin 38) i j, trOK g i j = true) : (coordComplexify W3_su6).map (cpull splitE 3).toLinearMap = csucc C2s := by rw [W3_su6,coordComplexify_succ,cpull_succ,trBaseSu hc]
theorem trW4 (hc : ∀ (g : Fin 38) i j, trOK g i j = true) : (coordComplexify W4).map (cpull splitE 4).toLinearMap = C4a := by rw [W4,coordComplexify_succ,cpull_succ,trW3 hc]; rfl
theorem trDim {k : ℕ} (S : Submodule ℝ (Form k)) : Module.finrank ℝ S = Module.finrank ℂ ((coordComplexify S).map (cpull splitE k).toLinearMap) := by
  classical
  exact (coordComplexify_finrank S).trans (Submodule.equivMapOfInjective _ (cpull splitE k).injective _).finrank_eq
theorem trRank {k : ℕ} (S : Submodule ℝ (Form (k+1))) (x : V) : rRank S x = cRank ((coordComplexify S).map (cpull splitE (k+1)).toLinearMap) (cpull1 splitE (scalarCast x)) := (coordComplexify_quotient_rank S x).trans (cpull_rank _ _ _)
end
end E6Su6Sp1InstantonComplex
