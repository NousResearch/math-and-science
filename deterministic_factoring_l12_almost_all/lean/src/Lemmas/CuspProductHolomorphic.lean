import Lemmas.CuspWeightZero
open UpperHalfPlane ModularForm
open scoped ModularForm Manifold MatrixGroups
namespace V7
noncomputable section
def cuspDiagonal (p : ℕ) (z : ℂ) : ℂ := ∏ i : Fin (p+1), (jp z - jp (branch p i z))
def cuspRoot (p : ℕ) (i : Fin (p+1)) (z : ℂ) : ℂ := w (aa z) (bb z)*(if i.val = p then (p:ℂ)^2 else 1)*g (aa (branch p i z)) (bb (branch p i z))
def cuspRootPolynomial (p : ℕ) (z : ℂ) : Polynomial ℂ := ∏ i : Fin (p+1), (Polynomial.X - Polynomial.C (cuspRoot p i z))
private lemma holAA (z : ℍ) : DifferentiableAt ℂ aa (z:ℂ) := by
  have h := (UpperHalfPlane.mdifferentiableAt_iff.mp (E₄.holo' z)).neg.div_const (48:ℂ)
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with v hv
  change aa v = -(E₄ (ofComplex v))/48
  rw [ofComplex_apply_of_im_pos hv]; exact aa_eq_neg_E₄_div (⟨v,hv⟩:ℍ)
private lemma holBB (z : ℍ) : DifferentiableAt ℂ bb (z:ℂ) := by
  have h := (UpperHalfPlane.mdifferentiableAt_iff.mp (E₆.holo' z)).div_const (864:ℂ)
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with v hv
  change bb v = E₆ (ofComplex v)/864
  rw [ofComplex_apply_of_im_pos hv]; exact bb_eq_E₆_div (⟨v,hv⟩:ℍ)
private lemma holDisc (z : ℍ) : DifferentiableAt ℂ (fun u => disc (aa u) (bb u)) (z:ℂ) := by
  exact (((holAA z).fun_pow 3).const_mul 4 |>.fun_add (((holBB z).fun_pow 2).const_mul 27)).const_mul (-16)
private lemma holW (z : ℍ) : DifferentiableAt ℂ (fun u => w (aa u) (bb u)) (z:ℂ) :=
  (((holAA z).const_mul _).fun_mul (holBB z)).div (holDisc z) (latticeCoordinate _ z.im_pos).1
private lemma holG (z : ℍ) : DifferentiableAt ℂ (fun u => g (aa u) (bb u)) (z:ℂ) :=
  (((holAA z).fun_pow 2).fun_mul (holBB z)).div (holDisc z) (latticeCoordinate _ z.im_pos).1
lemma branch_upper {p:ℕ} (hp:0<p) (i : Fin (p+1)) (z : ℍ) : 0 < (branch p i z).im := by
  unfold branch; split
  · simpa using mul_pos (show (0:ℝ)<p by exact_mod_cast hp) z.im_pos
  · rw [Complex.div_natCast_im]; simpa using div_pos z.im_pos (show (0:ℝ)<p by exact_mod_cast hp)
private lemma holBranch (p : ℕ) (i : Fin (p+1)) (z : ℍ) : DifferentiableAt ℂ (branch p i) (z:ℂ) := by
  unfold branch; split <;> fun_prop
private lemma holRoot {p : ℕ} (hp : 0<p) (i : Fin (p+1)) (z : ℍ) : DifferentiableAt ℂ (cuspRoot p i) (z:ℂ) := by
  let u : ℍ := ⟨branch p i z, branch_upper hp i z⟩
  exact ((holW z).mul_const _).mul ((holG u).comp (f:=branch p i) (z:ℂ) (holBranch p i z))
private lemma limToUpper {f : ℂ → ℂ} (h : ∀ z : ℍ, DifferentiableAt ℂ f (z:ℂ)) : MDiff (fun z : ℍ => f z) := by
  intro z; apply UpperHalfPlane.mdifferentiableAt_iff.mpr
  apply (h z).congr_of_eventuallyEq
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with v hv
  simp [Function.comp_apply, ofComplex_apply_of_im_pos hv]
private lemma holProdCoeff {ι : Type*} (s : Finset ι) (r : ι → ℂ → ℂ) (z : ℂ) (hr : ∀ i ∈ s, DifferentiableAt ℂ (r i) z) (k : ℕ) : DifferentiableAt ℂ (fun v => (∏ i ∈ s, (Polynomial.X - Polynomial.C (r i v))).coeff k) z := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    have he (v:ℂ) : (Polynomial.X - Polynomial.C (r i v)) * (∏ j ∈ s, (Polynomial.X - Polynomial.C (r j v))) = (∏ j ∈ s, (Polynomial.X - Polynomial.C (r j v))) * Polynomial.X - (∏ j ∈ s, (Polynomial.X - Polynomial.C (r j v))) * Polynomial.C (r i v) := by ring
    simp only [he,Polynomial.coeff_sub,Polynomial.coeff_mul_C]
    have hs : ∀ j ∈ s, DifferentiableAt ℂ (r j) z := fun j hj => hr j (Finset.mem_insert_of_mem hj)
    have hri := hr i (Finset.mem_insert_self ..)
    cases k with
    | zero => simp; exact (ih hs 0).mul hri
    | succ k => simp only [Polynomial.coeff_mul_X]; exact (ih hs k).fun_sub ((ih hs (k+1)).fun_mul hri)
theorem cuspProductHolomorphic (p : ℕ) (hp : 0<p) : MDiff (fun z : ℍ => cuspDiagonal p z) ∧ ∀ k : ℕ, MDiff (fun z : ℍ => (cuspRootPolynomial p z).coeff k) := by
  constructor
  · apply limToUpper; intro z
    apply DifferentiableAt.fun_finsetProd; intro i _
    let u : ℍ := ⟨branch p i z, branch_upper hp i z⟩
    exact (jp_hasDerivAt_eis z).differentiableAt.sub ((jp_hasDerivAt_eis u).differentiableAt.comp (f:=branch p i) (z:ℂ) (holBranch p i z))
  · intro k; apply limToUpper (f:=fun v => (cuspRootPolynomial p v).coeff k); intro z
    exact holProdCoeff _ _ _ (fun i _ => holRoot hp i z) k
end
end V7
