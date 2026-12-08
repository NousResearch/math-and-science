import Lemmas.SplitSparseRestrict
import Lemmas.SplitSuccRows
namespace F4Sp3Sp1InstantonComplex
noncomputable def zWedge {k : ℕ} (i : Fin 28) (a : IncTuple k → ℤ) (t : IncTuple (k+1)) : ℤ := ∑ j : Fin (k+1), if t.1 j = i then (-1:ℤ)^(j:ℕ) * a ⟨t.1 ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩ else 0
theorem zWedge_spec {k : ℕ} (i : Fin 28) (a : IncTuple k → ℤ) : cwedge (Pi.single i (1:ℂ)) (fun t => (a t : ℂ)) = fun t => (zWedge i a t : ℂ) := by
  ext t
  simp only [cwedge,zWedge,LinearMap.coe_mk,AddHom.coe_mk,Pi.single_apply,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs <;> simp
noncomputable def zTwo (j : Fin 24) (t : IncTuple 2) : ℤ := fastSplitEntry j (t.1 0) (t.1 1)
theorem zTwo_spec (j : Fin 24) : splitForm j = fun t => (zTwo j t : ℂ) := by
  funext t; simp only [splitForm,zTwo,fastSplitEntry_spec]
noncomputable def zThree (p : Fin 28 × Fin 24) := zWedge p.1 (zTwo p.2)
noncomputable def zFour (p : Fin 28 × (Fin 28 × Fin 24)) := zWedge p.1 (zThree p.2)
theorem z_rows_spec : C3a = Submodule.span ℂ (Set.range (fun p t => (zThree p t : ℂ))) ∧ C4a = Submodule.span ℂ (Set.range (fun p t => (zFour p t : ℂ))) := by
  have h3 : C3a = Submodule.span ℂ (Set.range (fun p t => (zThree p t : ℂ))) := by
    rw [C3a,C2a,csucc_span_rows]
    simp_rw [zTwo_spec,zWedge_spec]
    rfl
  refine ⟨h3,?_⟩
  rw [C4a,h3,csucc_span_rows]
  simp_rw [zWedge_spec]
  rfl
end F4Sp3Sp1InstantonComplex
