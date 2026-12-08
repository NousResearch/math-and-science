import Lemmas.AxisLin
import Lemmas.AxisSkew
namespace E7Su8InstantonComplex
noncomputable section
private theorem AxisSwap (a : AxisAlt 2) (x y : AxisV) : a ![x,y] = -a ![y,x] := by
  convert a.map_swap ![y,x] (i:=0) (j:=1) (by decide) using 1
  congr 1; funext i; fin_cases i <;> simp
private def AxisPair (i j : Fin 70) (h : i < j) : IncTuple 2 := ⟨![i,j],Fin.strictMono_iff_lt_succ.mpr (by intro k; fin_cases k; exact h)⟩
private lemma AxisEvalLt (g : Fin 63) {i j : Fin 70} (h : i < j) : AxisCfAlt 2 (splitForm g) ![AxisCb i,AxisCb j] = (splitEntry g i j : ℂ) := by
  have H := AxisCfApply (splitForm g) (AxisPair i j h)
  have he : AxisCb ∘ (AxisPair i j h).val = ![AxisCb i,AxisCb j] := by funext k; fin_cases k <;> rfl
  rw [he] at H; exact H
private theorem AxisEvalSigned (g : Fin 63) (i j : Fin 70) : AxisCfAlt 2 (splitForm g) ![AxisCb i,AxisCb j] = (splitEntry g i j : ℂ) := by
  rcases lt_trichotomy i j with h|rfl|h
  · exact AxisEvalLt g h
  · rw [(AxisCfAlt 2 (splitForm g)).map_eq_zero_of_eq ![AxisCb i,AxisCb i] (i:=0) (j:=1) rfl (by decide)]
    have he := AxisSkew g i i
    have hz : splitEntry g i i = 0 := by omega
    simp [hz]
  · rw [AxisSwap,AxisEvalLt g h,AxisSkew g i j,Int.cast_neg]
theorem AxisBase (q : Bool) (H : ∀ g i j, AxisSign q i * AxisSign q j * splitEntry g (AxisMove q i) (AxisMove q j) = AxisA q g * splitEntry (AxisGen q g) i j + AxisB q g * splitEntry 6 i j) : C2a.map (AxisPull (AxisLin q) 2).toLinearMap = C2a := by
  let e := AxisPull (AxisLin q) 2
  apply Submodule.eq_of_le_of_finrank_le
  · change (Submodule.span ℂ (Set.range splitForm)).map e.toLinearMap ≤ C2a
    rw [Submodule.map_span,Submodule.span_le]
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    have he : e (splitForm g) = (AxisA q g:ℂ) • splitForm (AxisGen q g) + (AxisB q g:ℂ) • splitForm 6 := by
      funext t
      rw [AxisPullApply]; simp_rw [AxisLinCb]; rw [AlternatingMap.map_smul_univ,Fin.prod_univ_two]
      have hv : (fun k => AxisCb (AxisMove q (t.val k))) = ![AxisCb (AxisMove q (t.val 0)),AxisCb (AxisMove q (t.val 1))] := by funext k; fin_cases k <;> rfl
      rw [hv,AxisEvalSigned]; change _ * _ * _ = _ * (splitEntry _ _ _ : ℂ) + _ * (splitEntry _ _ _ : ℂ)
      exact_mod_cast H g (t.val 0) (t.val 1)
    change e (splitForm g) ∈ C2a
    rw [he]; apply C2a.add_mem <;> apply C2a.smul_mem <;> exact Submodule.subset_span ⟨_,rfl⟩
  · exact (Submodule.equivMapOfInjective e.toLinearMap e.injective C2a).finrank_eq.le
end
end E7Su8InstantonComplex
