import Lemmas.SplitModel
namespace E8E7Sp1InstantonComplex.Transport
noncomputable section
variable {ι : Type*}
def reVec (z : ι → ℂ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (z i).re
def imVec (z : ι → ℂ) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i => (z i).im
def incl (v : EuclideanSpace ℝ ι) : ι → ℂ := fun i => (v i : ℂ)
def extend (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Submodule ℂ (ι → ℂ) where
  carrier := {z | reVec z ∈ S ∧ imVec z ∈ S}
  zero_mem' := ⟨S.zero_mem,S.zero_mem⟩
  add_mem' {x y} hx hy := ⟨S.add_mem hx.1 hy.1,S.add_mem hx.2 hy.2⟩
  smul_mem' a z hz := by
    change reVec (a • z) ∈ S ∧ imVec (a • z) ∈ S
    have hr : reVec (a • z) = a.re • reVec z - a.im • imVec z := by ext i; exact Complex.mul_re ..
    have hi : imVec (a • z) = a.re • imVec z + a.im • reVec z := by ext i; exact Complex.mul_im ..
    exact ⟨hr ▸ S.sub_mem (S.smul_mem _ hz.1) (S.smul_mem _ hz.2),hi ▸ S.add_mem (S.smul_mem _ hz.2) (S.smul_mem _ hz.1)⟩
@[simp] theorem re_incl (v : EuclideanSpace ℝ ι) : reVec (incl v) = v := rfl
@[simp] theorem im_incl (v : EuclideanSpace ℝ ι) : imVec (incl v) = 0 := rfl
theorem incl_decomp (z : ι → ℂ) : z = incl (reVec z) + Complex.I • incl (imVec z) := by
  funext i; apply Complex.ext <;> simp [incl,reVec,imVec,Complex.mul_re,Complex.mul_im]
theorem incl_ne_zero {v : EuclideanSpace ℝ ι} (h : v ≠ 0) : incl v ≠ 0 := fun hz => h (congrArg reVec hz)
theorem incl_mem {S : Submodule ℝ (EuclideanSpace ℝ ι)} {v : EuclideanSpace ℝ ι} : incl v ∈ extend S ↔ v ∈ S := by change _ ∧ _ ↔ _; simp
theorem extend_le {S : Submodule ℝ (EuclideanSpace ℝ ι)} {T : Submodule ℂ (ι → ℂ)} : extend S ≤ T ↔ ∀ v ∈ S, incl v ∈ T := by
  constructor
  · intro h v hv; exact h (incl_mem.mpr hv)
  · intro h z hz; rw [incl_decomp z]; exact T.add_mem (h _ hz.1) (T.smul_mem _ (h _ hz.2))
def inclLin : EuclideanSpace ℝ ι →ₗ[ℝ] (ι → ℂ) where
  toFun := incl
  map_add' x y := by funext i; exact Complex.ofReal_add ..
  map_smul' a v := by ext i; simp [incl,Complex.real_smul]
theorem extend_span (s : Set (EuclideanSpace ℝ ι)) : extend (Submodule.span ℝ s) = Submodule.span ℂ (incl '' s) := by
  let T := Submodule.span ℂ (incl '' s)
  apply le_antisymm
  · apply extend_le.mpr
    change Submodule.span ℝ s ≤ (T.restrictScalars ℝ).comap inclLin
    apply Submodule.span_le.mpr
    intro v hv; exact Submodule.subset_span ⟨v,hv,rfl⟩
  · apply Submodule.span_le.mpr; rintro _ ⟨v,hv,rfl⟩; exact incl_mem.mpr (Submodule.subset_span hv)
def extendEquiv (S : Submodule ℝ (EuclideanSpace ℝ ι)) : extend S ≃ₗ[ℝ] S × S where
  toFun z := (⟨reVec z.val,z.property.1⟩,⟨imVec z.val,z.property.2⟩)
  invFun p := ⟨fun i => ⟨p.1.val i,p.2.val i⟩,p.1.property,p.2.property⟩
  left_inv z := rfl
  right_inv p := rfl
  map_add' x y := rfl
  map_smul' a z := by ext <;> simp [reVec,imVec,Complex.real_smul]
theorem extend_dim [Fintype ι] (S : Submodule ℝ (EuclideanSpace ℝ ι)) : Module.finrank ℝ S = Module.finrank ℂ (extend S) := by
  have hp := (extendEquiv S).finrank_eq
  rw [Module.finrank_prod] at hp
  have ht := Module.finrank_mul_finrank ℝ ℂ (extend S)
  rw [Complex.finrank_real_complex] at ht
  omega
theorem incl_wedge {k : ℕ} (x : V) (a : Form k) : incl (wedge1 x a) = cwedge k (incl x) (incl a) := by funext t; simp [incl,wedge1,cwedge]
theorem extend_sup (A B : Submodule ℝ (EuclideanSpace ℝ ι)) : extend (A ⊔ B) = extend A ⊔ extend B := by
  apply le_antisymm
  · apply extend_le.mpr
    intro v hv; obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
    change inclLin (a+b) ∈ _; rw [map_add]; exact Submodule.add_mem_sup (incl_mem.mpr ha) (incl_mem.mpr hb)
  · have mono {U W : Submodule ℝ (EuclideanSpace ℝ ι)} (h : U ≤ W) : extend U ≤ extend W := fun _ hz => ⟨h hz.1,h hz.2⟩
    exact sup_le (mono le_sup_left) (mono le_sup_right)
theorem extend_range {k} (x : V) : extend (wedge1 (k:=k) x).range = (cwedge k (incl x)).range := by
  apply le_antisymm
  · apply extend_le.mpr; rintro _ ⟨a,rfl⟩; exact ⟨incl a,(incl_wedge x a).symm⟩
  · rintro _ ⟨a,rfl⟩
    rw [incl_decomp a,map_add,map_smul,←incl_wedge,←incl_wedge]
    exact Submodule.add_mem _ (incl_mem.mpr ⟨_,rfl⟩) (Submodule.smul_mem _ _ (incl_mem.mpr ⟨_,rfl⟩))
theorem scalar_rank {k} (S : Submodule ℝ (Form (k+1))) (x : V) : Module.finrank ℝ ↥(S ⊔ (wedge1 (k:=k) x).range) - Module.finrank ℝ S = Module.finrank ℂ ↥(extend S ⊔ (cwedge k (incl x)).range) - Module.finrank ℂ (extend S) := by
  classical
  rw [extend_dim (S ⊔ _),extend_dim S,extend_sup,extend_range]
end
end E8E7Sp1InstantonComplex.Transport
