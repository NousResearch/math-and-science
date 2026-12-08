import Lemmas.TrMix
import Lemmas.TrScalarRanks
import Lemmas.TrPullRank
namespace E7Spin12Sp1InstantonComplex
noncomputable section
private theorem fullRange : spin12sp1Subspace = Submodule.span ℝ (Set.range trForm) := by
  rw [spin12sp1Subspace,spin12Subspace,←Submodule.span_union]; congr 1; ext v; constructor
  · rintro (⟨g,rfl⟩|⟨g,rfl⟩); exact ⟨Fin.castAdd 3 g,Fin.append_left ..⟩; exact ⟨Fin.natAdd 66 g,Fin.append_right ..⟩
  · rintro ⟨g,rfl⟩; induction g using Fin.addCases (m:=66) (n:=3) with
    | left g => exact Or.inl ⟨g,(Fin.append_left ..).symm⟩
    | right g => exact Or.inr ⟨g,(Fin.append_right ..).symm⟩
private theorem map_span {I : Type*} (f : I → Form 2) : (coordComplexify (Submodule.span ℝ (Set.range f))).map (cpull splitE 2).toLinearMap = Submodule.span ℂ (Set.range (fun i => cpull splitE 2 (scalarCast (f i)))) := by rw [coordComplexify_span,Submodule.map_span,←Set.range_comp,←Set.range_comp]; rfl
private theorem cmp {n : ℕ} (h : n ≤ 69) (f : Fin 69 → CF 2) (T : Submodule ℂ (CF 2)) : Submodule.span ℂ (Set.range (fun i : Fin n => f ⟨i.val,by omega⟩)) ≤ T ↔ ∀ g : Fin 69, g.val < n → f g ∈ T := by
  rw [Submodule.span_le]; constructor
  · intro H g hg; exact H ⟨⟨g.val,hg⟩,rfl⟩
  · rintro H _ ⟨g,rfl⟩; exact H _ g.isLt
private theorem spaneq (hc : ∀ g i j, trCheck g i j = true) (n : ℕ) (hn : n=66 ∨ n=69) : Submodule.span ℂ (Set.range (fun i : Fin n => trP ⟨i.val,by omega⟩)) = Submodule.span ℂ (Set.range (fun i : Fin n => splitForm ⟨i.val,by omega⟩)) := by
  apply le_antisymm
  · apply (cmp (by omega) trP _).mpr; apply (trMem_iff hc _ n hn).mpr; exact (cmp (by omega) splitForm _).mp le_rfl
  · apply (cmp (by omega) splitForm _).mpr; apply (trMem_iff hc _ n hn).mp; exact (cmp (by omega) trP _).mp le_rfl
theorem trBaseFull (hc : ∀ g i j, trCheck g i j = true) : (coordComplexify spin12sp1Subspace).map (cpull splitE 2).toLinearMap = C2a := by rw [fullRange,map_span]; exact spaneq hc 69 (Or.inr rfl)
theorem trBaseSpin (hc : ∀ g i j, trCheck g i j = true) : (coordComplexify spin12Subspace).map (cpull splitE 2).toLinearMap = C2s := by
  rw [spin12Subspace,map_span,C2s,←spaneq hc 66 (Or.inl rfl)]; congr 2; funext i; change cpull splitE 2 (scalarCast (spin12Form i)) = cpull splitE 2 (scalarCast (trForm (Fin.castAdd 3 i))); rw [trForm,Fin.append_left]
theorem trW3 (hc : ∀ g i j, trCheck g i j = true) : (coordComplexify W3).map (cpull splitE 3).toLinearMap = C3a := by rw [W3,coordComplexify_succ,cpull_succ,trBaseFull hc]; rfl
theorem trW3Spin (hc : ∀ g i j, trCheck g i j = true) : (coordComplexify W3_spin12).map (cpull splitE 3).toLinearMap = csucc C2s := by rw [W3_spin12,coordComplexify_succ,cpull_succ,trBaseSpin hc]
theorem trW4 (hc : ∀ g i j, trCheck g i j = true) : (coordComplexify W4).map (cpull splitE 4).toLinearMap = C4a := by rw [W4,coordComplexify_succ,cpull_succ,trW3 hc]; rfl
private theorem trDim {k : ℕ} (S : Submodule ℝ (Form k)) : Module.finrank ℝ S = Module.finrank ℂ ((coordComplexify S).map (cpull splitE k).toLinearMap) := by
  classical
  exact (coordComplexify_finrank S).trans (Submodule.equivMapOfInjective _ (cpull splitE k).injective _).finrank_eq
theorem trDimsOfCheck (hc : ∀ g i j, trCheck g i j = true) : Module.finrank ℝ spin12Subspace = Module.finrank ℂ C2s ∧ Module.finrank ℝ spin12sp1Subspace = Module.finrank ℂ C2a ∧ Module.finrank ℝ W3_spin12 = Module.finrank ℂ (csucc C2s) ∧ Module.finrank ℝ W3 = Module.finrank ℂ C3a := by
  refine ⟨(trDim _).trans ?_,(trDim _).trans ?_,(trDim _).trans ?_,(trDim _).trans ?_⟩ <;> first | rw [trBaseSpin hc] | rw [trBaseFull hc] | rw [trW3Spin hc] | rw [trW3 hc]
theorem trTransportOfCheck (hc : ∀ g i j, trCheck g i j = true) (x : V) (hx : x ≠ 0) : ∃ z : Fin 64 → ℂ, z ≠ 0 ∧ Module.finrank ℝ (d1 x).range = cRank C2a z ∧ Module.finrank ℝ (d2 x).range = cRank C3a z ∧ Module.finrank ℝ (d3 x).range = cRank C4a z := by
  refine ⟨cpull1 splitE (scalarCast x), (cpull1 splitE).map_ne_zero_iff.mpr (scalarCast_ne_zero hx), ?_⟩
  obtain ⟨h1,h2,h3⟩ := trScalarRanks x
  refine ⟨h1.trans ((cpull_rank splitE _ _).trans ?_),h2.trans ((cpull_rank splitE _ _).trans ?_),h3.trans ((cpull_rank splitE _ _).trans ?_)⟩ <;> first | rw [trBaseFull hc] | rw [trW3 hc] | rw [trW4 hc]
end
end E7Spin12Sp1InstantonComplex
