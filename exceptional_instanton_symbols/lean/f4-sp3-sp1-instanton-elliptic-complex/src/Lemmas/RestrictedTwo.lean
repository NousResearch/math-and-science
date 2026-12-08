import Lemmas.DualEraseCert
namespace F4Sp3Sp1InstantonComplex
private def mkPair (p : RP) (h : p.1 < p.2) : IncTuple 2 := ⟨![p.1,p.2],Fin.strictMono_iff_lt_succ.mpr (by intro a; fin_cases a; exact h)⟩
private noncomputable def pairEval (i : Fin 28) : CF 2 →ₗ[ℂ] (RP → ℂ) := LinearMap.pi fun p => if h : goodP i p then LinearMap.proj (mkPair p h.1) else 0
private theorem eval_spec (i : Fin 28) (g : Fin 24) (p : RP) : pairEval i (erase i (splitForm g)) p = ((if goodP i p then splitEntry g p.1 p.2 else 0 : ℤ) : ℂ) := by
  by_cases h : goodP i p
  · have hh : ¬∃ j, (mkPair p h.1).val j = i := by rintro ⟨j,hj⟩; fin_cases j; exact h.2.1 hj; exact h.2.2 hj
    simp only [pairEval, LinearMap.pi_apply,dite_eq_left h,ite_eq_left h,LinearMap.proj_apply,LinearMap.coe_mk,AddHom.coe_mk,erase,ite_eq_right hh,splitForm]; rfl
  · simp [pairEval,h]
theorem restricted_two (i : Fin 28) : Module.finrank ℂ (C2a.map (erase i)) = 24 := by
  have hli : LinearIndependent ℂ (fun g => erase i (splitForm g)) := by
    apply LinearIndependent.of_comp (pairEval i)
    have he : (pairEval i) ∘ (fun g => erase i (splitForm g)) = fun g p => ((if goodP i p then splitEntry g p.1 p.2 else 0 : ℤ) : ℂ) := funext fun _ => funext (eval_spec i _)
    rw [he]; exact sparse_dual_sound _ (safeD i) zdiag (by decide +kernel) (dual_erase_cert i)
  rw [C2a,Submodule.map_span,←Set.range_comp]; exact finrank_span_eq_card hli
end F4Sp3Sp1InstantonComplex
