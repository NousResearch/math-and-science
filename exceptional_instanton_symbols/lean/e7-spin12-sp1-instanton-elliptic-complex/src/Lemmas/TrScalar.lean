import Lemmas.SplitDefs
namespace E7Spin12Sp1InstantonComplex
noncomputable section
variable {ι : Type*}
def scalarRe (z : ι → ℂ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (z i).re
def scalarIm (z : ι → ℂ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (z i).im
def scalarCast (v : EuclideanSpace ℝ ι) : ι → ℂ := fun i => (v i : ℂ)
def coordComplexify (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Submodule ℂ (ι → ℂ) where
  carrier := {z | scalarRe z ∈ S ∧ scalarIm z ∈ S}
  zero_mem' := ⟨S.zero_mem,S.zero_mem⟩
  add_mem' {x y} hx hy := ⟨S.add_mem hx.1 hy.1,S.add_mem hx.2 hy.2⟩
  smul_mem' a z hz := by
    change scalarRe (a • z) ∈ S ∧ scalarIm (a • z) ∈ S
    have hr : scalarRe (a • z) = a.re • scalarRe z - a.im • scalarIm z := by ext i; exact Complex.mul_re ..
    have hi : scalarIm (a • z) = a.re • scalarIm z + a.im • scalarRe z := by ext i; exact Complex.mul_im ..
    exact ⟨hr ▸ S.sub_mem (S.smul_mem _ hz.1) (S.smul_mem _ hz.2),hi ▸ S.add_mem (S.smul_mem _ hz.2) (S.smul_mem _ hz.1)⟩
@[simp] theorem scalarRe_cast (v : EuclideanSpace ℝ ι) : scalarRe (scalarCast v) = v := rfl
@[simp] theorem scalarIm_cast (v : EuclideanSpace ℝ ι) : scalarIm (scalarCast v) = 0 := rfl
theorem scalarCast_decompose (z : ι → ℂ) : z = scalarCast (scalarRe z) + Complex.I • scalarCast (scalarIm z) := by
  funext i; apply Complex.ext <;> simp [scalarCast,scalarRe,scalarIm,Complex.mul_re,Complex.mul_im]
theorem scalarCast_ne_zero {v : EuclideanSpace ℝ ι} (h : v ≠ 0) : scalarCast v ≠ 0 := fun hz => h (congrArg scalarRe hz)
theorem scalarCast_mem {S : Submodule ℝ (EuclideanSpace ℝ ι)} {v : EuclideanSpace ℝ ι} : scalarCast v ∈ coordComplexify S ↔ v ∈ S := by change _ ∧ _ ↔ _; simp
theorem coordComplexify_le {S : Submodule ℝ (EuclideanSpace ℝ ι)} {T : Submodule ℂ (ι → ℂ)} : coordComplexify S ≤ T ↔ ∀ v ∈ S, scalarCast v ∈ T := by
  constructor
  · intro h v hv; exact h (scalarCast_mem.mpr hv)
  · intro h z hz; rw [scalarCast_decompose z]; exact T.add_mem (h _ hz.1) (T.smul_mem _ (h _ hz.2))
def scalarCastLin : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℂ) where
  toFun := scalarCast
  map_add' x y := by funext i; exact Complex.ofReal_add ..
  map_smul' a v := by ext i; simp [scalarCast,Complex.real_smul]
theorem coordComplexify_span (s : Set (EuclideanSpace ℝ ι)) : coordComplexify (Submodule.span ℝ s) = Submodule.span ℂ (scalarCast '' s) := by
  let T := Submodule.span ℂ (scalarCast '' s)
  apply le_antisymm
  · apply coordComplexify_le.mpr
    change Submodule.span ℝ s ≤ (T.restrictScalars ℝ).comap scalarCastLin
    apply Submodule.span_le.mpr
    intro v hv; exact Submodule.subset_span ⟨v,hv,rfl⟩
  · apply Submodule.span_le.mpr; rintro _ ⟨v,hv,rfl⟩; exact scalarCast_mem.mpr (Submodule.subset_span hv)
def coordComplexifyEquiv (S : Submodule ℝ (EuclideanSpace ℝ ι)) : coordComplexify S ≃ₗ[ℝ] S × S where
  toFun z := (⟨scalarRe z.val,z.property.1⟩,⟨scalarIm z.val,z.property.2⟩)
  invFun p := ⟨fun i => ⟨p.1.val i,p.2.val i⟩,p.1.property,p.2.property⟩
  left_inv z := rfl
  right_inv p := rfl
  map_add' x y := rfl
  map_smul' a z := by ext <;> simp [scalarRe,scalarIm,Complex.real_smul]
theorem coordComplexify_finrank [Fintype ι] (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Module.finrank ℝ S = Module.finrank ℂ (coordComplexify S) := by
  have hp := (coordComplexifyEquiv S).finrank_eq
  rw [Module.finrank_prod] at hp
  have ht := Module.finrank_mul_finrank ℝ ℂ (coordComplexify S)
  rw [Complex.finrank_real_complex] at ht
  omega
end
end E7Spin12Sp1InstantonComplex
