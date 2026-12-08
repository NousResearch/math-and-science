import Lemmas.SplitDefs
namespace F4Sp3Sp1InstantonComplex
private theorem cwedge_expand {k : ℕ} (x : Fin 28 → ℂ) (a : CF k) : cwedge x a = ∑ i, x i • cwedge (Pi.single i (1:ℂ)) a := by
  ext t
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  simp [Pi.single_apply,ite_mul,mul_ite,mul_comm,mul_left_comm,mul_assoc]
theorem csucc_span_rows {k : ℕ} {I : Type*} (v : I → CF k) : csucc (Submodule.span ℂ (Set.range v)) = Submodule.span ℂ (Set.range (fun p : Fin 28 × I => cwedge (Pi.single p.1 (1:ℂ)) (v p.2))) := by
  apply le_antisymm
  · apply iSup_le
    intro x
    rw [Submodule.map_le_iff_le_comap,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change cwedge x (v i) ∈ Submodule.span ℂ (Set.range (fun p : Fin 28 × I => cwedge (Pi.single p.1 (1:ℂ)) (v p.2)))
    rw [cwedge_expand]
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j,i),rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,i⟩,rfl⟩
    exact Submodule.mem_iSup_of_mem (Pi.single j (1:ℂ)) (Submodule.mem_map_of_mem (Submodule.subset_span ⟨i,rfl⟩))
end F4Sp3Sp1InstantonComplex
