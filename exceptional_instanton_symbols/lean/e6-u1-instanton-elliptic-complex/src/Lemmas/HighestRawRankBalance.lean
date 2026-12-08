import Lemmas.HighestBlockSections
import Lemmas.GradeRankIncrement
namespace E6InstantonComplex
noncomputable section
set_option maxRecDepth 4000
private theorem complexKer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (S : Submodule ℝ E) : (((Sᗮ.orthogonalProjectionOnto : E →ₗ[ℝ] Sᗮ).baseChange ℂ)).ker = (S.subtype.baseChange ℂ).range := by
  let p : E →ₗ[ℝ] Sᗮ := Sᗮ.orthogonalProjectionOnto
  let q : E →ₗ[ℝ] S := S.orthogonalProjectionOnto
  have split : S.subtype.comp q + Sᗮ.subtype.comp p = LinearMap.id := LinearMap.ext (fun x => Submodule.starProjection_add_starProjection_orthogonal (K:=S) x)
  have c := congrArg (LinearMap.baseChange ℂ) split
  rw [LinearMap.baseChange_add,LinearMap.baseChange_comp,LinearMap.baseChange_comp,LinearMap.baseChange_id] at c
  apply le_antisymm
  · intro x hx; have he := LinearMap.congr_fun c x; refine ⟨q.baseChange ℂ x,?_⟩
    change (p.baseChange ℂ) x = 0 at hx
    simpa only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.id_apply,hx,map_zero,add_zero] using he
  · apply LinearMap.range_le_ker_iff.mpr
    change p.baseChange ℂ ∘ₗ S.subtype.baseChange ℂ = 0
    rw [← LinearMap.baseChange_comp]
    have hp : p.comp S.subtype = 0 := by
      apply LinearMap.ext; intro w; change Sᗮ.orthogonalProjectionOnto (w : E) = (0:Sᗮ)
      exact (Submodule.orthogonalProjectionOnto_eq_zero_iff (K:=Sᗮ) (v:=(w:E))).2 (S.le_orthogonal_orthogonal w.property)
    rw [hp,LinearMap.baseChange_zero]
abbrev highestIdealThree : Submodule ℂ (PencilC (Form 3)) := (W3.subtype.baseChange ℂ).range
def rawGradeOff (k : Fin 7) : Submodule ℂ (PencilC (Form 3)) := Submodule.span ℂ {y | ∃ (a : Fin 54) (t : IncTuple 2), highestWeight a + (highestWeight (t.val 0) + highestWeight (t.val 1)) ≠ (k.val:ℤ)-1 ∧ y = pencilWedge 2 (highestMixedAxis a) (gradeRawPair t)}
private theorem off_map (k : Fin 7) : (rawGradeOff k).map highestProjectThree = gradeOff k := by
  unfold rawGradeOff gradeOff; rw [Submodule.map_span]; congr 1; ext y; constructor
  · rintro ⟨_,⟨a,t,h,rfl⟩,rfl⟩; exact ⟨a,t,h,rfl⟩
  · rintro ⟨a,t,h,rfl⟩; exact ⟨_,⟨a,t,h,rfl⟩,rfl⟩
def gradeRawColumns (j : Fin 7) : (GradePair j → ℂ) →ₗ[ℂ] PencilC (Form 3) := by
  classical exact Fintype.linearCombination ℂ (fun t : GradePair j => pencilWedge 2 pencilAlpha (gradeRawPair t.val))
private theorem rawBlock (j : Fin 7) : highestBlock j = (gradeOff j).mkQ.comp (highestProjectThree.comp (gradeRawColumns j)) := by
  classical
  apply LinearMap.ext; intro u
  change (gradeOff j).mkQ (pencilD pencilAlpha (Fintype.linearCombination ℂ _ u)) = (gradeOff j).mkQ (highestProjectThree (Fintype.linearCombination ℂ _ u))
  simp only [Fintype.linearCombination_apply,map_sum,map_smul,highestWedgeProjection]
/-- The diagonal block rank is the increment in the space of raw frozen cubics after adjoining just the alpha-columns; no projection matrix is needed. -/
theorem highestRawRankBalance (j : Fin 7) : Module.finrank ℂ (highestBlock j).range + Module.finrank ℂ (rawGradeOff j ⊔ highestIdealThree : Submodule ℂ (PencilC (Form 3))) = Module.finrank ℂ ((rawGradeOff j ⊔ highestIdealThree) ⊔ (gradeRawColumns j).range : Submodule ℂ (PencilC (Form 3))) := by
  let P := highestProjectThree
  let B := gradeRawColumns j
  have h := gradeRankIncrement P (rawGradeOff j) B.range
  have hker : P.ker = highestIdealThree := complexKer W3
  rw [hker] at h
  suffices hh : Module.finrank ℂ (highestBlock j).range = Module.finrank ℂ (((rawGradeOff j).map P).mkQ.comp (P.comp B.range.subtype)).range by rw [hh]; exact h
  change Module.finrank ℂ (highestBlock j).range = Module.finrank ℂ (((rawGradeOff j).map highestProjectThree).mkQ.comp (P.comp B.range.subtype)).range
  rw [off_map,rawBlock]
  let C := (gradeOff j).mkQ.comp P
  change Module.finrank ℂ (C.comp B).range = Module.finrank ℂ (C.comp B.range.subtype).range
  have hr : (C.comp B).range = (C.comp B.range.subtype).range := by rw [LinearMap.range_comp,LinearMap.range_comp,Submodule.range_subtype]
  rw [hr]
end
end E6InstantonComplex
