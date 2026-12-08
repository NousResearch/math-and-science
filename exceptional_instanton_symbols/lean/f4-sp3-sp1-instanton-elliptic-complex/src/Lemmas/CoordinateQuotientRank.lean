import Lemmas.CoordinateComplexification
import Lemmas.RealQuotient
namespace F4Sp3Sp1InstantonComplex
noncomputable section
variable {ι κ : Type*}
theorem coordComplexify_comap (S : Submodule ℝ (EuclideanSpace ℝ κ)) (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (g : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (h : ∀ a, scalarCast (f a) = g (scalarCast a)) : coordComplexify (S.comap f) = (coordComplexify S).comap g := by
  ext z
  have hz : g z = scalarCast (f (scalarRe z)) + Complex.I • scalarCast (f (scalarIm z)) := calc
    g z = g (scalarCast (scalarRe z) + Complex.I • scalarCast (scalarIm z)) := congrArg g (scalarCast_decompose z)
    _ = _ := by rw [map_add,map_smul,←h,←h]
  change (f (scalarRe z) ∈ S ∧ f (scalarIm z) ∈ S) ↔ (scalarRe (g z) ∈ S ∧ scalarIm (g z) ∈ S)
  rw [hz]
  have har (a b : EuclideanSpace ℝ κ) : scalarRe (scalarCast a + Complex.I • scalarCast b) = a := by ext i; simp [scalarRe,scalarCast,Complex.mul_re]
  have hai (a b : EuclideanSpace ℝ κ) : scalarIm (scalarCast a + Complex.I • scalarCast b) = b := by ext i; simp [scalarIm,scalarCast,Complex.mul_im]
  rw [har,hai]
theorem coordComplexify_rank_mkQ [Fintype ι] [Fintype κ] (S : Submodule ℝ (EuclideanSpace ℝ κ)) (f : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ κ) (g : (ι → ℂ) →ₗ[ℂ] (κ → ℂ)) (h : ∀ a, scalarCast (f a) = g (scalarCast a)) : Module.finrank ℝ (S.mkQ.comp f).range = Module.finrank ℂ ((coordComplexify S).mkQ.comp g).range := by
  have hr := (S.mkQ.comp f).finrank_range_add_finrank_ker
  have hc := ((coordComplexify S).mkQ.comp g).finrank_range_add_finrank_ker
  rw [LinearMap.ker_comp,Submodule.ker_mkQ] at hr hc
  have he := coordComplexify_finrank (S.comap f)
  rw [coordComplexify_comap S f g h] at he
  have hd : Module.finrank ℝ (EuclideanSpace ℝ ι) = Module.finrank ℂ (ι → ℂ) := by simp
  omega
theorem scalarCast_wedge {k : ℕ} (x : V) (a : Form k) : scalarCast (wedge1 x a) = cwedge (scalarCast x) (scalarCast a) := by
  funext t; simp [scalarCast,wedge1,cwedge]
theorem coordComplexify_quotient_rank {k : ℕ} (S : Submodule ℝ (Form (k+1))) (x : V) : rRank S x = cRank (coordComplexify S) (scalarCast x) := by
  classical
  exact coordComplexify_rank_mkQ S (wedge1 x) (cwedge (scalarCast x)) (scalarCast_wedge x)
end
end F4Sp3Sp1InstantonComplex
