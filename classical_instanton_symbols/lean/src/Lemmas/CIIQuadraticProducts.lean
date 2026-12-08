import Lemmas.CIIQuadraticOneForms
namespace CartanClassicalInstantonSymbols
variable {q k : ℕ}
abbrev CiiEval (q k : ℕ) := (Fin k → CiiInput q) → ℂ
noncomputable def ciiEv (w : Alt (Fin q × Fin 4) k) : CiiEval q k := fun v => (w v : ℂ)
noncomputable def ciiEvalIdeal (S : Submodule ℝ (Alt (Fin q × Fin 4) k)) : Submodule ℂ (CiiEval q k) := Submodule.span ℂ {f | ∃ w ∈ S, f = ciiEv w}
noncomputable def ciiNext (S : Submodule ℝ (Alt (Fin q × Fin 4) k)) := Submodule.span ℝ {w | ∃ ξ, ∃ t ∈ S, w = wedge1 ξ t}
noncomputable def ciiWedgeE (q k : ℕ) : (CiiInput q → ℂ) →ₗ[ℂ] CiiEval q k →ₗ[ℂ] CiiEval q (k+1) := LinearMap.mk₂ ℂ (fun f g v => ∑ j : Fin (k+1), (-1:ℂ)^j.val * f (v j) * g (v ∘ j.succAbove))
  (by intro a b g; funext v; simp [mul_add,add_mul,Finset.sum_add_distrib])
  (by intro c a g; funext v; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring)
  (by intro a b g; funext v; simp [mul_add,Finset.sum_add_distrib])
  (by intro c a g; funext v; simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring)
lemma cii_ev_wedge (ξ : CiiInput q) (w : Alt (Fin q × Fin 4) k) : ciiEv (wedge1 ξ w) = ciiWedgeE q k (fun x : CiiInput q => ((dotProduct ξ x : ℝ) : ℂ)) (ciiEv w) := by
  funext v; change ((wedge1 ξ w v : ℝ) : ℂ) = ∑ j : Fin (k+1), _; rw [wedge_insert_apply]; simp [ciiEv]
lemma cii_ev_mem_colorNext (S : Submodule ℝ (Alt (Fin q × Fin 4) k)) (w : Alt (Fin q × Fin 4) (k+1)) (hw : w ∈ ciiNext S) : ciiEv w ∈ Submodule.map₂ (ciiWedgeE q k) (ciiAllOnes q) (ciiEvalIdeal S) := by
  let P := Submodule.map₂ (ciiWedgeE q k) (ciiAllOnes q) (ciiEvalIdeal S)
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨ξ,t,ht,rfl⟩ := hw; rw [cii_ev_wedge]; apply Submodule.apply_mem_map₂; exact Submodule.subset_span ⟨ξ,rfl⟩; exact Submodule.subset_span ⟨t,ht,rfl⟩
  | zero =>
    have he : ciiEv (0 : Alt (Fin q × Fin 4) (k+1)) = 0 := by funext x; simp [ciiEv]
    rw [he]; exact P.zero_mem
  | add w t _ _ hw ht =>
    have he : ciiEv (w+t) = ciiEv w + ciiEv t := by funext x; simp [ciiEv]
    rw [he]; exact P.add_mem hw ht
  | smul c w _ hw =>
    have he : ciiEv (c • w) = (c:ℂ) • ciiEv w := by funext x; simp [ciiEv]
    rw [he]; exact P.smul_mem _ hw
lemma cii_next_eq (S : Submodule ℝ (Alt (Fin q × Fin 4) k)) : ciiEvalIdeal (ciiNext S) = Submodule.map₂ (ciiWedgeE q k) (ciiOnes q) (ciiEvalIdeal S) := by
  rw [← cii_ones_span]; apply le_antisymm
  · apply Submodule.span_le.mpr; rintro _ ⟨w,hw,rfl⟩; exact cii_ev_mem_colorNext _ _ hw
  · rw [ciiAllOnes,ciiEvalIdeal,Submodule.map₂_span_span]; apply Submodule.span_le.mpr; rintro _ ⟨_,⟨ξ,rfl⟩,_,⟨t,ht,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨wedge1 ξ t,Submodule.subset_span ⟨ξ,t,ht,rfl⟩,(cii_ev_wedge ξ t).symm⟩
noncomputable def ciiUncurry (q : ℕ) : CiiQEval q →ₗ[ℂ] CiiEval q 2 where
  toFun f v := f (v 0) (v 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
lemma cii_quadratic_uncurry (q : ℕ) : ciiEvalIdeal (K_CII1 q) = (ciiColorSpan q).map (ciiUncurry q) := by
  rw [← cii_quadratic_span,ciiLiteralSpan,Submodule.map_span]; apply congrArg (Submodule.span ℂ); ext f; constructor
  · rintro ⟨w,hw,rfl⟩; refine ⟨_,⟨w,hw,rfl⟩,?_⟩; funext v; have h : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
    simp [ciiEv,ciiUncurry,ciiReval,h]
  · rintro ⟨_,⟨w,hw,rfl⟩,rfl⟩; refine ⟨w,hw,?_⟩; funext v; have h : ![v 0,v 1] = v := by funext i; fin_cases i <;> rfl
    simp [ciiEv,ciiUncurry,ciiReval,h]
noncomputable def ciiCubicIdeal (q : ℕ) := Submodule.map₂ (ciiWedgeE q 2) (ciiOnes q) ((ciiColorSpan q).map (ciiUncurry q))
noncomputable def ciiQuarticIdeal (q : ℕ) := Submodule.map₂ (ciiWedgeE q 3) (ciiOnes q) (ciiCubicIdeal q)
theorem cii_quadratic_products (q : ℕ) : ciiEvalIdeal (I3 (K_CII1 q)) = ciiCubicIdeal q ∧ ciiEvalIdeal (I4 (K_CII1 q)) = ciiQuarticIdeal q := by
  have h : ciiEvalIdeal (I3 (K_CII1 q)) = ciiCubicIdeal q := by change ciiEvalIdeal (ciiNext _) = _; rw [cii_next_eq,cii_quadratic_uncurry]; rfl
  refine ⟨h,?_⟩; change ciiEvalIdeal (ciiNext _) = _; rw [cii_next_eq,h]; rfl
end CartanClassicalInstantonSymbols
