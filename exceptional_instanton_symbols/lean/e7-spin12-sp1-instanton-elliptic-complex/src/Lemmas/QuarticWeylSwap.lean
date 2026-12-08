import Lemmas.QuarticWeylAction
import Lemmas.QuarticWeylSwapData
namespace E7Spin12Sp1InstantonComplex
open AxisExterior
open private evalSigned from Lemmas.AxisSymmetry
namespace QuarticWeyl
noncomputable section
private theorem nz (q : Fin 5) (i : Fin 64) : (swS q i : ℂ) ≠ 0 := by unfold swS paritySign; split <;> norm_num
private def swE (q : Fin 5) : CV ≃ₗ[ℂ] CV := (LinearEquiv.piCongrRight fun i : Fin 64 => LinearEquiv.smulOfUnit (M := ℂ) (Units.mk0 (swS q i : ℂ) (nz q i))) ≪≫ₗ LinearEquiv.funCongrLeft ℂ ℂ (swP q).symm
private theorem basis (q : Fin 5) (i : Fin 64) : swE q (cb i) = (swS q i : ℂ) • cb (swP q i) := by
  funext j; obtain ⟨k,rfl⟩ := (swP q).surjective j
  change (swS q ((swP q).symm (swP q k)) : ℂ) * cb i ((swP q).symm (swP q k)) = (swS q i : ℂ) * cb (swP q i) (swP q k)
  rw [Equiv.symm_apply_apply]; simp only [Pi.basisFun_apply,Pi.single_apply,Equiv.apply_eq_iff_eq]; split <;> simp_all
private theorem stable (q : Fin 5) : C2a.map (cpull (swE q) 2).toLinearMap = C2a := by
  let e := cpull (swE q) 2
  apply Submodule.eq_of_le_of_finrank_le
  · change (Submodule.span ℂ (Set.range splitForm)).map e.toLinearMap ≤ C2a
    rw [Submodule.map_span,Submodule.span_le]; rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    obtain ⟨h,s,hg⟩ := swap_entries q g
    have he : e (splitForm g) = (s:ℂ) • splitForm h := by
      funext t; rw [cpull_apply]; simp_rw [basis]; rw [AlternatingMap.map_smul_univ,Fin.prod_univ_two]
      have hv : (fun k => cb (swP q (t.val k))) = ![cb (swP q (t.val 0)),cb (swP q (t.val 1))] := by funext k; fin_cases k <;> rfl
      rw [hv,evalSigned]; change (_:ℂ) * _ * _ = (s:ℂ) * (splitEntry h (t.val 0) (t.val 1) : ℂ)
      exact_mod_cast hg (t.val 0) (t.val 1)
    change e (splitForm g) ∈ C2a; rw [he]; exact C2a.smul_mem _ (Submodule.subset_span ⟨h,rfl⟩)
  · exact (e.finrank_map_eq C2a).ge
def swapC (q : Fin 5) : Equiv.Perm (Fin 7) := Equiv.swap ⟨q.val,by omega⟩ ⟨q.val+1,by omega⟩
def swapA (q : Fin 5) : Weight →+ Weight where
  toFun w := w ∘ swapC q
  map_zero' := rfl
  map_add' _ _ := rfl
private theorem weights : ∀ (q : Fin 5) (i : Fin 64) (u : Fin 7), vecWt (swP q i) u = vecWt i (swapC q u) := by decide +kernel
private theorem fixe : ∀ q, swP q 0 = 0 := by decide +kernel
theorem swap_rank (d : Bool) (q : Fin 5) (w : Weight) : Module.finrank ℂ (qBlock d (swapA q w)) = Module.finrank ℂ (qBlock d w) := by
  apply rank_step d w (swP q) (swE q) _ (basis q) (stable q) (swapA q)
  · intro x y he; funext u; obtain ⟨v,rfl⟩ := (swapC q).surjective u; exact congrFun he v
  · intro i; exact funext (weights q i)
  · exact fun _ => fixe q
end
end QuarticWeyl
end E7Spin12Sp1InstantonComplex
