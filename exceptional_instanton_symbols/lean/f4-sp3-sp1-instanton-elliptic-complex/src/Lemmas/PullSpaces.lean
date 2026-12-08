import Lemmas.PullRank
import Lemmas.SplitPullEntries
import Lemmas.SplitEntryReplay
import Lemmas.SplitIndependent
import Lemmas.RealTwoDims
namespace F4Sp3Sp1InstantonComplex
noncomputable section
abbrev pull2 := (cpull splitE 2).toLinearMap
private def out (g : Fin 24) : CF 2 := if g=22 then (2:ℂ) • (splitForm 22 + splitForm 23) else if g=23 then (2*Complex.I) • (splitForm 23 - splitForm 22) else (if realMode g then (2:ℂ) else -2*Complex.I) • splitForm g
private theorem gen (g : Fin 24) : pull2 (scalarCast (realForms g)) = out g := by
  funext t; let i := t.val 0; let j := t.val 1
  have H := split_pull_entries g t; change cpull splitE 2 _ t = (rzR g i j : ℂ) + (rzI g i j : ℂ)*Complex.I at H
  rw [(split_entry_replay g i j (t.property (by decide : (0:Fin 2)<1))).1,(split_entry_replay g i j (t.property (by decide : (0:Fin 2)<1))).2] at H
  rw [show pull2 (scalarCast (realForms g)) t = _ from H]; by_cases h : g=22 <;> by_cases q : g=23 <;> by_cases r : realMode g <;> subst_vars <;> simp_all [out,outR,outI,splitForm,realMode,i,j] <;> ring
theorem pull_spaces : literalC2s.map pull2 = C2s ∧ literalC2.map pull2 = C2a := by
  have ds := coordComplexify_finrank sp3Subspace; rw [coordComplexify_sp3] at ds
  have da := coordComplexify_finrank sp3sp1Subspace; rw [coordComplexify_sp3sp1] at da
  have hs := (Submodule.equivMapOfInjective pull2 (cpull splitE 2).injective literalC2s).finrank_eq
  have ha := (Submodule.equivMapOfInjective pull2 (cpull splitE 2).injective literalC2).finrank_eq
  constructor
  · apply Submodule.eq_of_le_of_finrank_le
    · rw [literalC2s,Submodule.map_span]; apply Submodule.span_le.mpr; rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
      change pull2 (scalarCast (sp3Form g)) ∈ C2s
      rw [←show realForms (Fin.castAdd 3 g) = sp3Form g from Fin.append_left ..,gen]; have H : ∀ i : Fin 21, Fin.castAdd 3 i ≠ 22 ∧ Fin.castAdd 3 i ≠ 23 := by decide
      rw [out,ite_eq_right (H g).1,ite_eq_right (H g).2]; exact C2s.smul_mem _ (Submodule.subset_span ⟨g,rfl⟩)
    · rw [←hs,←ds,real_two_dims.1,split_two_ranks.1]
  · apply Submodule.eq_of_le_of_finrank_le
    · rw [literalC2,Submodule.map_span]; apply Submodule.span_le.mpr; rintro _ ⟨_,⟨g,rfl⟩,rfl⟩; rw [gen]; have hh (s : Fin 24) : splitForm s ∈ C2a := Submodule.subset_span ⟨s,rfl⟩
      unfold out; split_ifs <;> first | exact C2a.smul_mem _ (C2a.add_mem (hh _) (hh _)) | exact C2a.smul_mem _ (C2a.sub_mem (hh _) (hh _)) | exact C2a.smul_mem _ (hh _)
    · rw [←ha,←da,real_two_dims.2.1,split_two_ranks.2]
end
end F4Sp3Sp1InstantonComplex
