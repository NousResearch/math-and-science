import Lemmas.RotationRawProduct
namespace F4InstantonComplex.RotCert
open FrameCert
noncomputable abbrev b (n : Fin 27) := ac (raw n)
def certRow : Unit ⊕ Fin 26 → Row
| .inl _ => [(0,1),(1,1),(2,1)]
| .inr j => if j=0 then [(0,1),(1,-1)] else if j=1 then [(0,1),(1,1),(2,-2)] else [(j.val+1,1)]
def certQA : Unit ⊕ Fin 26 → QA
| .inl _ => ⟨1,1,1,0,0,0⟩
| .inr j => u j
noncomputable def certS : Unit ⊕ Fin 26 → ℝ
| .inl _ => 1
| .inr j => scale j
lemma cert_row_spec : ∀ j, qr (certRow j) = certQA j := by decide +kernel
lemma cert_mem_ok : ∀ j, (certRow j).all (fun p => decide (p.1<27)) = true := by decide +kernel
lemma cert_s_eq (j) : ev (certRow j) = certS j • certBasis j := by
  rw [← ac_qr,cert_row_spec]; cases j with
  | inl a =>
    cases a; norm_num [certQA,certS,certBasis,Module.Basis.prod_apply,ac,ra,EX,jtrace]; funext i; rfl
  | inr j =>
    simp only [certS,certQA,certBasis,Module.Basis.prod_apply,Sum.elim_inr,Function.comp_apply,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,LinearMap.inr_apply,Prod.smul_mk,smul_zero]
    change ac (u j) = (0,scale j • eVec j)
    unfold ac; rw [ra_ofRep (u_spec j),←EX_DX (0,scale j • eVec j),DX_zero]; congr 1; dsimp [toAlbert,Albert.smul]; rw [Albert.mk.injEq]; exact ⟨by ring,by ring,by ring,rfl,rfl,rfl⟩
private lemma ev_mem (r : Row) (hr : ∀ p ∈ r, p.1<27) : ev r ∈ Submodule.span ℝ (Set.range b) := by
  induction r with
  | nil => exact Submodule.zero_mem _
  | cons p r ih =>
    rcases p with ⟨n,k⟩; apply Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (⟨n,hr _ List.mem_cons_self⟩ : Fin 27)))) (ih (fun p hp => hr p (List.mem_cons_of_mem _ hp)))
theorem raw_span : Submodule.span ℝ (Set.range b) = ⊤ := by
  apply top_unique; rw [← certBasis.span_eq]; apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  have h := ev_mem (certRow j) (fun p hp => of_decide_eq_true (List.all_eq_true.mp (cert_mem_ok j) p hp))
  rw [cert_s_eq] at h
  have hn : certS j ≠ 0 := by cases j with | inl a => exact one_ne_zero | inr i => exact ne_of_gt (scale_pos i)
  simpa [smul_smul,hn] using Submodule.smul_mem _ (certS j)⁻¹ h
end F4InstantonComplex.RotCert
