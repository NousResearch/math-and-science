import Lemmas.CoordinateQuotientRank
import Lemmas.SplitSuccRows
import Lemmas.ScaleReal
namespace F4Sp3Sp1InstantonComplex
noncomputable section
theorem coordComplexify_eq_span (ι : Type*) (S : Submodule ℝ (EuclideanSpace ℝ ι)) : coordComplexify S = Submodule.span ℂ (Set.range (fun a : S => scalarCast a.val)) := by
  apply le_antisymm
  · apply coordComplexify_le.mpr
    intro a ha; exact Submodule.subset_span ⟨⟨a,ha⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩; exact scalarCast_mem.mpr a.property
theorem coordComplexify_succ {k : ℕ} (S : Submodule ℝ (Form k)) : coordComplexify (Submodule.span ℝ {η : Form (k+1) | ∃ (x : V) (a : Form k), a ∈ S ∧ η = wedge1 x a}) = csucc (coordComplexify S) := by
  classical
  apply le_antisymm
  · rw [coordComplexify_span]; apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨x,a,ha,rfl⟩,rfl⟩
    rw [scalarCast_wedge]
    exact Submodule.mem_iSup_of_mem (scalarCast x) (Submodule.mem_map_of_mem (scalarCast_mem.mpr ha))
  · rw [coordComplexify_eq_span _ S,csucc_span_rows]; apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,a⟩,rfl⟩
    let x : V := WithLp.toLp 2 (Pi.single i (1:ℝ))
    have he : scalarCast x = Pi.single i (1:ℂ) := by funext j; by_cases h : j=i <;> simp [scalarCast,x,h]
    change cwedge (Pi.single i (1:ℂ)) (scalarCast a.val) ∈ _
    rw [←he,←scalarCast_wedge]
    exact scalarCast_mem.mpr (Submodule.subset_span ⟨x,a.val,a.property,rfl⟩)
def literalC2 := Submodule.span ℂ (Set.range (fun g => scalarCast (realForms g)))
def literalC2s := Submodule.span ℂ (Set.range (fun g => scalarCast (sp3Form g)))
theorem coordComplexify_sp3 : coordComplexify sp3Subspace = literalC2s := by
  rw [sp3Subspace,coordComplexify_span]; exact congrArg (Submodule.span ℂ) (Set.range_comp' scalarCast sp3Form).symm
theorem coordComplexify_sp3sp1 : coordComplexify sp3sp1Subspace = literalC2 := by
  have ha : sp3sp1Subspace = Submodule.span ℝ (Set.range realForms) := by
    rw [sp3sp1Subspace,sp3Subspace,←Submodule.span_union]; congr 1; ext v; constructor
    · rintro (⟨g,rfl⟩|⟨g,rfl⟩); exact ⟨Fin.castAdd 3 g,Fin.append_left ..⟩; exact ⟨Fin.natAdd 21 g,Fin.append_right ..⟩
    · rintro ⟨g,rfl⟩; induction g using Fin.addCases (m:=21) (n:=3) with
      | left g => exact Or.inl ⟨g,(Fin.append_left ..).symm⟩
      | right g => exact Or.inr ⟨g,(Fin.append_right ..).symm⟩
  rw [ha,coordComplexify_span]; exact congrArg (Submodule.span ℂ) (Set.range_comp' scalarCast realForms).symm
theorem coordComplexify_W3sp3 : coordComplexify W3_sp3 = csucc literalC2s := by rw [W3_sp3,coordComplexify_succ,coordComplexify_sp3]
theorem coordComplexify_W3 : coordComplexify W3 = csucc literalC2 := by rw [W3,coordComplexify_succ,coordComplexify_sp3sp1]
theorem coordComplexify_W4 : coordComplexify W4 = csucc (csucc literalC2) := by rw [W4,coordComplexify_succ,coordComplexify_W3]
theorem literal_quotient_ranks (x : V) : rRank sp3sp1Subspace x = cRank literalC2 (scalarCast x) ∧ rRank W3 x = cRank (csucc literalC2) (scalarCast x) ∧ rRank W4 x = cRank (csucc (csucc literalC2)) (scalarCast x) := by
  refine ⟨?_,?_,?_⟩
  · rw [←coordComplexify_sp3sp1]; exact coordComplexify_quotient_rank _ x
  · rw [←coordComplexify_W3]; exact coordComplexify_quotient_rank _ x
  · rw [←coordComplexify_W4]; exact coordComplexify_quotient_rank _ x
end
end F4Sp3Sp1InstantonComplex
