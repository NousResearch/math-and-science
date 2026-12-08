import Lemmas.SplitGamma
import Lemmas.RealRankModel
namespace Spin10InstantonComplex
noncomputable section
abbrev atReal {k : ℕ} (u : IncTuple k → ℝ) : Form k := (EuclideanSpace.equiv (IncTuple k) ℝ).symm u
def Rpart {k : ℕ} (v : CF k) : Form k := atReal fun t => (v t).re
def Ipart {k : ℕ} (v : CF k) : Form k := atReal fun t => (v t).im
def liftPair {k : ℕ} (u v : Form k) : CF k := fun t => ⟨u t,v t⟩
@[simp] theorem Rpart_lift {k} (u v : Form k) : Rpart (liftPair u v) = u := by ext t; rfl
@[simp] theorem Ipart_lift {k} (u v : Form k) : Ipart (liftPair u v) = v := by ext t; rfl
@[simp] theorem lift_parts {k} (v : CF k) : liftPair (Rpart v) (Ipart v) = v := rfl
@[simp] theorem rp_add {k} (u v : CF k) : Rpart (u+v) = Rpart u + Rpart v := by ext t; rfl
@[simp] theorem ip_add {k} (u v : CF k) : Ipart (u+v) = Ipart u + Ipart v := by ext t; rfl
@[simp] theorem rp_scale {k} (c : ℂ) (u : CF k) : Rpart (c • u) = c.re • Rpart u - c.im • Ipart u := by ext t; rfl
@[simp] theorem ip_scale {k} (c : ℂ) (u : CF k) : Ipart (c • u) = c.re • Ipart u + c.im • Rpart u := by ext t; rfl
def extendReal {k} (U : Submodule ℝ (Form k)) : Submodule ℂ (CF k) where
  carrier := {u | Rpart u ∈ U ∧ Ipart u ∈ U}
  zero_mem' := ⟨U.zero_mem,U.zero_mem⟩
  add_mem' hu hv := ⟨by rw [rp_add]; exact U.add_mem hu.1 hv.1,by rw [ip_add]; exact U.add_mem hu.2 hv.2⟩
  smul_mem' c u hu := ⟨by rw [rp_scale]; exact U.sub_mem (U.smul_mem _ hu.1) (U.smul_mem _ hu.2),by rw [ip_scale]; exact U.add_mem (U.smul_mem _ hu.2) (U.smul_mem _ hu.1)⟩
def partsEquiv {k} (U : Submodule ℝ (Form k)) : extendReal U ≃ₗ[ℝ] U × U where
  toFun z := (⟨Rpart z.val,z.property.1⟩,⟨Ipart z.val,z.property.2⟩)
  invFun p := ⟨liftPair p.1 p.2,by exact ⟨by simp,by simp⟩⟩
  left_inv z := rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' c z := by apply Prod.ext <;> apply Subtype.ext <;> ext t <;> simp [Rpart,Ipart,Complex.real_smul,Complex.mul_re,Complex.mul_im]
theorem extendReal_finrank {k} (U : Submodule ℝ (Form k)) : Module.finrank ℂ (extendReal U) = Module.finrank ℝ U := by
  have h := (partsEquiv U).finrank_eq
  rw [← Module.finrank_mul_finrank ℝ ℂ,Complex.finrank_real_complex,Module.finrank_prod] at h
  omega

theorem extendReal_sup {k} (U W : Submodule ℝ (Form k)) : extendReal (U ⊔ W) = extendReal U ⊔ extendReal W := by
  ext z; constructor
  · intro h
    obtain ⟨u,hu,w,hw,e⟩ := Submodule.mem_sup.mp h.1
    obtain ⟨v,hv,y,hy,f⟩ := Submodule.mem_sup.mp h.2
    apply Submodule.mem_sup.mpr
    refine ⟨liftPair u v,⟨by simpa using hu,by simpa using hv⟩,liftPair w y,⟨by simpa using hw,by simpa using hy⟩,?_⟩
    rw [← lift_parts z,← e,← f]; rfl
  · intro h; obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp h
    exact ⟨by rw [rp_add]; exact Submodule.add_mem_sup hu.1 hw.1,by rw [ip_add]; exact Submodule.add_mem_sup hu.2 hw.2⟩

def complexX (x : V) : CV := fun i => x i
theorem cwedge_lift (k : ℕ) (x : V) (u v : Form k) : cwedge k (complexX x) (liftPair u v) = liftPair (wedge1 x u) (wedge1 x v) := by
  have hr (n : ℕ) : ((-1:ℂ)^n).re = (-1:ℝ)^n := calc
    _ = ((((-1:ℝ)^n : ℝ) : ℂ)).re := by congr 1; push_cast; rfl
    _ = _ := rfl
  have hi (n : ℕ) : ((-1:ℂ)^n).im = 0 := calc
    _ = ((((-1:ℝ)^n : ℝ) : ℂ)).im := by congr 1; push_cast; rfl
    _ = _ := rfl
  funext t; apply Complex.ext <;> simp [cwedge,complexX,liftPair,wedge1,Complex.mul_re,Complex.mul_im,hr,hi]
theorem extendReal_wedge_range (k : ℕ) (x : V) : extendReal (@wedge1 k x).range = (cwedge k (complexX x)).range := by
  ext w; constructor
  · intro h
    obtain ⟨u,hu⟩ := h.1; obtain ⟨v,hv⟩ := h.2
    exact ⟨liftPair u v,by rw [cwedge_lift,hu,hv,lift_parts]⟩
  · rintro ⟨u,rfl⟩
    rw [← lift_parts u,cwedge_lift]
    exact ⟨⟨_,(Rpart_lift _ _).symm⟩,⟨_,(Ipart_lift _ _).symm⟩⟩
def unsplitGrow (k : ℕ) (z : CV) := Module.finrank ℂ ↥(extendReal (realIdeal (k+1)) ⊔ (cwedge k z).range) - Module.finrank ℂ (extendReal (realIdeal (k+1)))
theorem realGrow_complex (k : ℕ) (x : V) : realGrow k x = unsplitGrow k (complexX x) := by
  unfold realGrow unsplitGrow
  rw [← extendReal_finrank (realIdeal (k+1) ⊔ (@wedge1 k x).range), extendReal_sup, extendReal_wedge_range,extendReal_finrank]
end
end Spin10InstantonComplex
