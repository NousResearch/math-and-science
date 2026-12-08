import Lemmas.FrozenForms
namespace Spin10InstantonComplex
noncomputable section
abbrev RealGen := {p : Fin 10 × Fin 10 // p.1 < p.2}
def realGen (g : Option RealGen) : Form 2 := g.elim kahlerForm (fun p => spin10Form p.val.1 p.val.2)
def realThreeCol (p : Fin 32 × Option RealGen) := wedge1 (EuclideanSpace.single p.1 (1:ℝ)) (realGen p.2)
def realWedgeSpan (I : Submodule ℝ (Form 2)) := Submodule.span ℝ {v | ∃ (x : V) (w : Form 2), w ∈ I ∧ v = wedge1 x w}
theorem realThree_span_family {ι : Type*} (f : ι → Form 2) : realWedgeSpan (Submodule.span ℝ (Set.range f)) = Submodule.span ℝ (Set.range (fun p : Fin 32 × ι => wedge1 (EuclideanSpace.single p.1 1) (f p.2))) := by
  let S := Submodule.span ℝ (Set.range (fun p : Fin 32 × ι => wedge1 (EuclideanSpace.single p.1 1) (f p.2)))
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,w,hw,rfl⟩
    have hb (g : ι) : wedge1 x (f g) ∈ S := by
      let L : V →ₗ[ℝ] Form 3 := { toFun := fun y => wedge1 y (f g), map_add' := fun a b => by rw [(wedge_parameter a b 1).1]; rfl, map_smul' := fun r a => by rw [(wedge_parameter a a r).2]; rfl }
      let b := (EuclideanSpace.basisFun (Fin 32) ℝ).toBasis
      change L x ∈ S
      rw [← b.sum_repr x,map_sum]
      apply S.sum_mem; intro j _; rw [map_smul]; apply S.smul_mem
      exact Submodule.subset_span ⟨(j,g), by simp [L,b]⟩
    exact (Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact hb g) : Submodule.span ℝ (Set.range f) ≤ S.comap (wedge1 x)) hw
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a,g⟩,rfl⟩
    exact Submodule.subset_span ⟨_,_,Submodule.subset_span (Set.mem_range_self g),rfl⟩
theorem realThree_spans : W3_spin10 = Submodule.span ℝ (Set.range (fun p : Fin 32 × RealGen => realThreeCol (p.1,some p.2))) ∧ W3 = Submodule.span ℝ (Set.range realThreeCol) := by
  have hs : spin10Subspace = Submodule.span ℝ (Set.range (realGen ∘ some)) := by
    unfold spin10Subspace; congr 1; ext w; constructor
    · rintro ⟨i,j,h,rfl⟩; exact ⟨⟨(i,j),h⟩,rfl⟩
    · rintro ⟨p,rfl⟩; exact ⟨_,_,p.property,rfl⟩
  have hf : spin10u1Subspace = Submodule.span ℝ (Set.range realGen) := by
    rw [spin10u1Subspace,hs,← Submodule.span_union]; congr 1; ext w; constructor
    · rintro (⟨g,rfl⟩|rfl)
      · exact ⟨some g,rfl⟩
      · exact ⟨none,rfl⟩
    · rintro ⟨(_|g),rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨g,rfl⟩
  change realWedgeSpan spin10Subspace = _ ∧ realWedgeSpan spin10u1Subspace = _
  rw [hs,hf]; exact ⟨realThree_span_family _,realThree_span_family _⟩
end
end Spin10InstantonComplex
