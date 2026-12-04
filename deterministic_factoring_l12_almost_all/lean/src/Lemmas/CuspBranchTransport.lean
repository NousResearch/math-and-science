import Lemmas.CuspWeightLaws
open UpperHalfPlane ModularForm
open scoped ModularForm MatrixGroups
namespace V7
noncomputable section
def cuspIdxDen (p : ℕ) (i : Fin (p+1)) : ℂ := if i.val=p then 1 else p
def cuspBranchH {p : ℕ} (hp:0<p) (i : Fin (p+1)) (z : ℍ) : ℍ := ⟨_,branch_upper hp i z⟩
/-- Transport witnesses consist of an index permutation and a unimodular change of representative, with lower-row automorphy factors. -/
def cuspTransport (p : ℕ) (hp:0<p) (γ : SL(2,ℤ)) := ∃ e : Equiv.Perm (Fin (p+1)), ∀ (i : Fin (p+1)) (z : ℍ), ∃ U : SL(2,ℤ), cuspBranchH hp i (γ • z) = U • cuspBranchH hp (e i) z ∧ cuspDen U (cuspBranchH hp (e i) z) * cuspIdxDen p (e i) = cuspIdxDen p i * cuspDen γ z
private lemma denidx_ne {p : ℕ} (hp:0<p) (i : Fin (p+1)) : cuspIdxDen p i ≠ 0 := by
  unfold cuspIdxDen; split
  · exact one_ne_zero
  · exact_mod_cast hp.ne'
private lemma corr_mul {p : ℕ} (i : Fin (p+1)) : (if i.val=p then (p:ℂ)^2 else 1) * (cuspIdxDen p i)^2 = (p:ℂ)^2 := by unfold cuspIdxDen; split <;> simp
private lemma transportRoots {p : ℕ} (hp:0<p) (γ : SL(2,ℤ)) (ht : cuspTransport p hp γ) (z : ℍ) : cuspDiagonal p (γ • z : ℍ) = cuspDiagonal p z ∧ cuspRootPolynomial p (γ • z : ℍ) = cuspRootPolynomial p z := by
  obtain ⟨e,he⟩ := ht
  have hw := cuspWeightLaws γ z
  have hj (i : Fin (p+1)) : jp (branch p i (γ • z : ℍ)) = jp (branch p (e i) z) := by
    obtain ⟨U,hU,_⟩ := he i z
    change jp (cuspBranchH hp i (γ • z) : ℍ) = _
    rw [hU]; exact (cuspWeightLaws U _).1
  have hr (i : Fin (p+1)) : cuspRoot p i (γ • z : ℍ) = cuspRoot p (e i) z := by
    obtain ⟨U,hU,hm⟩ := he i z
    unfold cuspRoot; rw [hw.2.1]
    change _ * g (aa (cuspBranchH hp i (γ • z) : ℍ)) (bb (cuspBranchH hp i (γ • z) : ℍ)) = _
    rw [hU, (cuspWeightLaws U _).2.2]
    have hg : cuspDen γ z ≠ 0 := by
      have := denom_ne_zero ((Matrix.SpecialLinearGroup.mapGL ℝ) γ) z
      simpa [cuspDen,denom,Matrix.SpecialLinearGroup.mapGL] using this
    have hUden := (eq_div_iff (denidx_ne hp (e i))).mpr hm
    rw [hUden]
    have hi := (eq_div_iff (pow_ne_zero 2 (denidx_ne hp i))).mpr (corr_mul i)
    have h_e := (eq_div_iff (pow_ne_zero 2 (denidx_ne hp (e i)))).mpr (corr_mul (e i))
    rw [hi,h_e]
    change _ = _ * g (aa (cuspBranchH hp (e i) z : ℍ)) (bb (cuspBranchH hp (e i) z : ℍ))
    field_simp [hg,denidx_ne hp i,denidx_ne hp (e i)]
  constructor
  · unfold cuspDiagonal; simp only [hw.1,hj]; exact Equiv.prod_comp e (fun j => jp z-jp (branch p j z))
  · unfold cuspRootPolynomial; simp only [hr]; exact Equiv.prod_comp e (fun j => Polynomial.X-Polynomial.C (cuspRoot p j z))
private lemma inv_from_gens (H:ℍ→ℂ) (hs : ∀ z, H (ModularGroup.S • z) = H z) (ht : ∀ z,H (ModularGroup.T • z)=H z) : cuspSLInvariant H := by
  have eqslash (a : SL(2,ℤ)) (h : ∀ z,H (a • z)=H z) : H ∣[(0:ℤ)] a = H := by funext z; simpa [ModularForm.SL_slash_apply] using h z
  intro γ z
  have := congrFun (SlashInvariantForm.slash_action_generators_SL2Z (eqslash _ hs) (eqslash _ ht) γ) z
  simpa [ModularForm.SL_slash_apply] using this
theorem cuspInvarianceOfTransport (p : ℕ) (hp:0<p) (hS : cuspTransport p hp ModularGroup.S) (hT : cuspTransport p hp ModularGroup.T) : cuspSLInvariant (fun z => cuspDiagonal p z) ∧ ∀ k : ℕ, cuspSLInvariant (fun z => (cuspRootPolynomial p z).coeff k) := by
  constructor
  · exact inv_from_gens _ (fun z => (transportRoots hp _ hS z).1) (fun z => (transportRoots hp _ hT z).1)
  · intro k; apply inv_from_gens
    · intro z; exact congrArg (fun P : Polynomial ℂ => P.coeff k) (transportRoots hp _ hS z).2
    · intro z; exact congrArg (fun P : Polynomial ℂ => P.coeff k) (transportRoots hp _ hT z).2
end
end V7
