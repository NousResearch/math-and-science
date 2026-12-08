import Lemmas.SplitDefs
namespace E7Su8InstantonComplex
noncomputable section
variable {ι : Type*}
def trRe (z : ι → ℂ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (z i).re
def trIm (z : ι → ℂ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (z i).im
def trCast (v : EuclideanSpace ℝ ι) : ι → ℂ := fun i => (v i : ℂ)
def trComplexify (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Submodule ℂ (ι → ℂ) where
  carrier := {z | trRe z ∈ S ∧ trIm z ∈ S}
  zero_mem' := ⟨S.zero_mem,S.zero_mem⟩
  add_mem' {x y} hx hy := ⟨S.add_mem hx.1 hy.1,S.add_mem hx.2 hy.2⟩
  smul_mem' a z hz := by
    change trRe (a • z) ∈ S ∧ trIm (a • z) ∈ S
    have hr : trRe (a • z) = a.re • trRe z - a.im • trIm z := by ext i; exact Complex.mul_re ..
    have hi : trIm (a • z) = a.re • trIm z + a.im • trRe z := by ext i; exact Complex.mul_im ..
    exact ⟨hr ▸ S.sub_mem (S.smul_mem _ hz.1) (S.smul_mem _ hz.2),hi ▸ S.add_mem (S.smul_mem _ hz.2) (S.smul_mem _ hz.1)⟩
@[simp] theorem trRe_cast (v : EuclideanSpace ℝ ι) : trRe (trCast v) = v := rfl
@[simp] theorem trIm_cast (v : EuclideanSpace ℝ ι) : trIm (trCast v) = 0 := rfl
theorem trCast_decompose (z : ι → ℂ) : z = trCast (trRe z) + Complex.I • trCast (trIm z) := by
  funext i; apply Complex.ext <;> simp [trCast,trRe,trIm,Complex.mul_re,Complex.mul_im]
theorem trCast_ne_zero {v : EuclideanSpace ℝ ι} (h : v ≠ 0) : trCast v ≠ 0 := fun hz => h (congrArg trRe hz)
theorem trCast_mem {S : Submodule ℝ (EuclideanSpace ℝ ι)} {v : EuclideanSpace ℝ ι} : trCast v ∈ trComplexify S ↔ v ∈ S := by change _ ∧ _ ↔ _; simp
theorem trComplexify_le {S : Submodule ℝ (EuclideanSpace ℝ ι)} {T : Submodule ℂ (ι → ℂ)} : trComplexify S ≤ T ↔ ∀ v ∈ S, trCast v ∈ T := by
  constructor
  · intro h v hv; exact h (trCast_mem.mpr hv)
  · intro h z hz; rw [trCast_decompose z]; exact T.add_mem (h _ hz.1) (T.smul_mem _ (h _ hz.2))
def trCastLin : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℂ) where
  toFun := trCast
  map_add' x y := by funext i; exact Complex.ofReal_add ..
  map_smul' a v := by ext i; simp [trCast,Complex.real_smul]
theorem trComplexify_span (s : Set (EuclideanSpace ℝ ι)) : trComplexify (Submodule.span ℝ s) = Submodule.span ℂ (trCast '' s) := by
  let T := Submodule.span ℂ (trCast '' s)
  apply le_antisymm
  · apply trComplexify_le.mpr
    change Submodule.span ℝ s ≤ (T.restrictScalars ℝ).comap trCastLin
    apply Submodule.span_le.mpr
    intro v hv; exact Submodule.subset_span ⟨v,hv,rfl⟩
  · apply Submodule.span_le.mpr; rintro _ ⟨v,hv,rfl⟩; exact trCast_mem.mpr (Submodule.subset_span hv)
def trComplexifyEquiv (S : Submodule ℝ (EuclideanSpace ℝ ι)) : trComplexify S ≃ₗ[ℝ] S × S where
  toFun z := (⟨trRe z.val,z.property.1⟩,⟨trIm z.val,z.property.2⟩)
  invFun p := ⟨fun i => ⟨p.1.val i,p.2.val i⟩,p.1.property,p.2.property⟩
  left_inv z := rfl
  right_inv p := rfl
  map_add' x y := rfl
  map_smul' a z := by ext <;> simp [trRe,trIm,Complex.real_smul]
theorem trComplexify_finrank [Fintype ι] (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Module.finrank ℝ S = Module.finrank ℂ (trComplexify S) := by
  have hp := (trComplexifyEquiv S).finrank_eq
  rw [Module.finrank_prod] at hp
  have ht := Module.finrank_mul_finrank ℝ ℂ (trComplexify S)
  rw [Complex.finrank_real_complex] at ht
  omega
end
end E7Su8InstantonComplex
