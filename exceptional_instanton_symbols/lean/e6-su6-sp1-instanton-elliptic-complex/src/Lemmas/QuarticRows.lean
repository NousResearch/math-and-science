import Lemmas.SplitDefs
namespace E6Su6Sp1InstantonComplex.QuarticRows
private theorem expand {k : ℕ} (x : Fin 40 → ℂ) (a : CF k) : cwedge x a = ∑ i, x i • cwedge (Pi.single i (1:ℂ)) a := by
  ext t
  simp only [cwedge,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
  simp [Pi.single_apply,ite_mul,mul_ite,mul_comm,mul_left_comm,mul_assoc]
theorem csucc_span_rows {k : ℕ} {I : Type*} (v : I → CF k) : csucc (Submodule.span ℂ (Set.range v)) = Submodule.span ℂ (Set.range (fun p : Fin 40 × I => cwedge (Pi.single p.1 (1:ℂ)) (v p.2))) := by
  apply le_antisymm
  · apply iSup_le; intro x
    rw [Submodule.map_le_iff_le_comap,Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    change cwedge x (v i) ∈ Submodule.span ℂ (Set.range (fun p : Fin 40 × I => cwedge (Pi.single p.1 (1:ℂ)) (v p.2)))
    rw [expand]; apply Submodule.sum_mem; intro j _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(j,i),rfl⟩)
  · apply Submodule.span_le.mpr; rintro _ ⟨⟨j,i⟩,rfl⟩
    exact Submodule.mem_iSup_of_mem (Pi.single j (1:ℂ)) (Submodule.mem_map_of_mem (Submodule.subset_span ⟨i,rfl⟩))
def zWedge {k : ℕ} (i : Fin 40) (a : IncTuple k → ℤ) (t : IncTuple (k+1)) : ℤ := ∑ j : Fin (k+1), if t.1 j = i then (-1:ℤ)^(j:ℕ) * a ⟨t.1 ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩ else 0
theorem zWedge_spec {k : ℕ} (i : Fin 40) (a : IncTuple k → ℤ) : cwedge (Pi.single i (1:ℂ)) (fun t => (a t : ℂ)) = fun t => (zWedge i a t : ℂ) := by
  ext t
  simp only [cwedge,zWedge,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,Int.cast_sum]
  apply Finset.sum_congr rfl; intro j _; split_ifs <;> simp
def zTwo (j : Fin 38) (t : IncTuple 2) : ℤ := splitEntry j (t.1 0) (t.1 1)
theorem zTwo_spec (j : Fin 38) : splitForm j = fun t => (zTwo j t : ℂ) := rfl
def zThree (p : Fin 40 × Fin 38) := zWedge p.1 (zTwo p.2)
abbrev Ix := Fin 40 × Fin 40 × Fin 38
def zFour (p : Ix) := zWedge p.1 (zThree p.2)
theorem z_rows_spec : C3a = Submodule.span ℂ (Set.range (fun p t => (zThree p t : ℂ))) ∧ C4a = Submodule.span ℂ (Set.range (fun p t => (zFour p t : ℂ))) := by
  have h3 : C3a = Submodule.span ℂ (Set.range (fun p t => (zThree p t : ℂ))) := by
    rw [C3a,C2a,csucc_span_rows]; simp_rw [zTwo_spec,zWedge_spec]; rfl
  refine ⟨h3,?_⟩; rw [C4a,h3,csucc_span_rows]; simp_rw [zWedge_spec]; rfl
end E6Su6Sp1InstantonComplex.QuarticRows
