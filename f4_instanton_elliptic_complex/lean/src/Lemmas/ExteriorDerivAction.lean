import Lemmas.ExteriorWedgeAction
import Lemmas.TraceSkew
import Lemmas.FrameBilinear
namespace F4InstantonComplex
noncomputable section
def derivEval (A B u v : V) : ℝ := 1/2 * jtrace (jmul (jderiv (toAlbert A) (toAlbert B) (toAlbert u)) (toAlbert v))
private theorem de_swap (A B u v : V) : derivEval A B u v = -derivEval A B v u := by
  have h := trace_skew A B u v
  rw [product_comm (toAlbert u)] at h
  unfold derivEval; linarith
private theorem de_add (A B u v w : V) : derivEval A B u (v+w) = derivEval A B u v + derivEval A B u w := by
  unfold derivEval
  rw [ta_add,product_comm _ (Albert.add _ _),jm_add,product_comm (toAlbert v),product_comm (toAlbert w)]
  simp only [jtrace,Albert.add]; ring
private theorem de_smul (A B u v : V) (r : ℝ) : derivEval A B u (r • v) = r * derivEval A B u v := by
  unfold derivEval
  rw [ta_smul,product_comm _ (Albert.smul _ _),jm_smul,product_comm (toAlbert v)]
  simp only [jtrace,Albert.smul]; ring
private theorem de_add' (A B u v w : V) : derivEval A B (u+v) w = derivEval A B u w + derivEval A B v w := by
  rw [de_swap A B (u+v),de_add,de_swap A B w u,de_swap A B w v]; ring
private theorem de_smul' (A B u v : V) (r : ℝ) : derivEval A B (r • u) v = r * derivEval A B u v := by
  rw [de_swap A B (r • u),de_smul,de_swap A B v u]; ring

def derivAlt (A B : V) : V [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toMultilinearMap := MultilinearMap.mk' (fun x : Fin 2 → V => derivEval A B (x 0) (x 1))
    (by intro m i x y; fin_cases i <;> simp [de_add,de_add'])
    (by intro m i r x; fin_cases i <;> simp [de_smul,de_smul'])
  map_eq_zero_of_eq' := by
    intro x i j hij hne
    change derivEval A B (x 0) (x 1) = 0
    have h : x 0 = x 1 := by fin_cases i <;> fin_cases j <;> first | exact hij | exact hij.symm | contradiction
    rw [h]; have := de_swap A B (x 1) (x 1); linarith

theorem derivEval_invariant (g : V ≃ₗᵢ[ℝ] V) (hg : AlbertAction g) (A B u v : V) : derivEval (g A) (g B) (g u) (g v) = derivEval A B u v := by
  obtain ⟨a,hta,hm,hs,ht,_⟩ := hg
  unfold derivEval jderiv
  simp only [← hta,← hm,← hs,ht]
theorem formAlt_deriv (A B : V) : formAlt (derivForm A B) = derivAlt A B := by
  apply alt_ext_inc; intro t; rw [formAlt_coord]; rfl

theorem formAct_deriv (g : V ≃ₗᵢ[ℝ] V) (hg : AlbertAction g) (A B : V) : formAct g 2 (derivForm A B) = derivForm (g A) (g B) := by
  have h (x : Fin 2 → V) : formAlt (formAct g 2 (derivForm A B)) (g ∘ x) = formAlt (derivForm (g A) (g B)) (g ∘ x) := by
    rw [formAlt_act, formAlt_deriv, formAlt_deriv]
    exact (derivEval_invariant g hg A B (x 0) (x 1)).symm
  ext t
  have hh := h (g.symm ∘ (eVec ∘ t.val))
  simpa only [← Function.comp_assoc, LinearIsometryEquiv.self_comp_symm, Function.id_comp,formAlt_coord] using hh

theorem formAct_f4 (g : V ≃ₗᵢ[ℝ] V) (hg : AlbertAction g) (w : Form 2) : formAct g 2 w ∈ f4Subspace ↔ w ∈ f4Subspace := by
  let e := (formAct g 2).toLinearEquiv
  have h : f4Subspace.map e.toLinearMap = f4Subspace := by
    unfold f4Subspace; rw [Submodule.map_span]; congr 1
    ext z
    constructor
    · rintro ⟨_,⟨A,B,rfl⟩,rfl⟩
      exact ⟨g A,g B,formAct_deriv g hg A B⟩
    · rintro ⟨A,B,rfl⟩
      refine ⟨derivForm (g.symm A) (g.symm B),⟨_,_,rfl⟩,?_⟩
      change formAct g 2 _ = _
      simp only [formAct_deriv g hg,LinearIsometryEquiv.apply_symm_apply]
  change e w ∈ f4Subspace ↔ _
  conv_lhs => rw [← h]
  constructor
  · rintro ⟨u, hu, he⟩
    exact e.injective he ▸ hu
  · intro hw; exact ⟨w,hw,rfl⟩
end
end F4InstantonComplex
