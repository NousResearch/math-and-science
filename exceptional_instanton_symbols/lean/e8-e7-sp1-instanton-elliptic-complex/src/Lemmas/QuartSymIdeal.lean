import Lemmas.AxisSymmetry
namespace E8E7Sp1InstantonComplex
open private ha from Lemmas.AxisSymmetry
open private unpackLT from Lemmas.AxisSparse
open private axEval from Lemmas.AxisAssembly
namespace QuartSym
private theorem checked (q : Fin 9) (g : Fin 136) : AxisSparse.go q g = true := List.all_eq_true.mp (show (List.finRange 136).all (AxisSparse.go q) = true from ha q) g (List.mem_finRange _)
theorem ideal_move (q : Fin 9) (k : ℕ) : (splitIdeal false k).map (AxisPull (axLin q) k).toLinearMap = splitIdeal false k := by
  apply axis_pull_ideal
  rw [splitIdeal,Submodule.map_span,Submodule.span_le]
  rintro _ ⟨_,⟨g,_,rfl⟩,rfl⟩
  have hf : AxisPull (axLin q) 2 (splitForm g) = ((axCert q g).1:ℂ) • splitForm (axCert q g).2 + (axExtra q g:ℂ) • splitForm 6 := by
    funext t
    rw [AxisPullApply]; simp_rw [axLinCb]; rw [AlternatingMap.map_smul_univ,Fin.prod_univ_two]
    have hv : (fun a => AxisCb (axMove q (t.val a))) = ![AxisCb (axMove q (t.val 0)),AxisCb (axMove q (t.val 1))] := by funext a; fin_cases a <;> rfl
    rw [hv,axEval]
    have hlt : t.val 0 < t.val 1 := t.property (by decide)
    have he (f : Fin 136) : splitForm f t = (axEntry f (t.val 0) (t.val 1) : ℂ) := by rw [axEntry,ite_eq_left hlt]; rfl
    simp only [Pi.add_apply,Pi.smul_apply,he,smul_eq_mul]
    exact_mod_cast unpackLT (checked q g) hlt
  change AxisPull (axLin q) 2 (splitForm g) ∈ _
  rw [hf]; apply Submodule.add_mem <;> apply Submodule.smul_mem <;> apply Submodule.subset_span <;> exact ⟨_,Or.inl rfl,rfl⟩
end QuartSym
end E8E7Sp1InstantonComplex
