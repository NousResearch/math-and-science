import Lemmas.CIIQuadraticNative
namespace CartanClassicalInstantonSymbols
open scoped Quaternion Matrix
open Matrix
variable {q : ℕ}
abbrev CiiQEval (q : ℕ) := CiiInput q → CiiInput q → ℂ
noncomputable def ciiColor (r : Fin 2) (u : Fin q × Fin 2) : CiiInput q →ₗ[ℝ] ℂ where
  toFun x := ciiBlock (rowPack _ x u.1) r u.2
  map_add' x y := by rcases u with ⟨i,k⟩; fin_cases r <;> fin_cases k <;> apply Complex.ext <;> simp [ciiBlock,rowPack] <;> ring
  map_smul' t x := by rcases u with ⟨i,k⟩; fin_cases r <;> fin_cases k <;> apply Complex.ext <;> simp [ciiBlock,rowPack]
noncomputable def ciiColorMinor (f g : CiiInput q →ₗ[ℝ] ℂ) : CiiQEval q := fun x y => f x * g y - f y * g x
noncomputable def ciiSwap (u v : Fin q × Fin 2) : CiiQEval q := ciiColorMinor (ciiColor 0 u) (ciiColor 1 v) + ciiColorMinor (ciiColor 0 v) (ciiColor 1 u)
noncomputable def ciiOmega (r s : Fin 2) : CiiQEval q := ∑ i : Fin q, ciiColorMinor (ciiColor r (i,0)) (ciiColor s (i,1))
noncomputable def ciiReval (f : CiiInput q → CiiInput q → ℝ) : CiiQEval q := fun x y => (f x y : ℂ)
noncomputable def ciiRCoeff (b : ℍ) : Matrix (Fin 2) (Fin 2) ℂ := !![⟨b.imJ,b.imK⟩,⟨-b.re,-b.imI⟩;⟨b.re,-b.imI⟩,⟨b.imJ,-b.imK⟩]
lemma cii_right_formula (i j : Fin q) (b : ℍ) : (2:ℂ) • ciiReval (ciiPairR i j b) = ∑ r : Fin 2, ∑ s : Fin 2, ciiRCoeff b r s • ciiSwap (i,r) (j,s) := by
  funext x y; simp only [Fin.sum_univ_two,Pi.add_apply,Pi.smul_apply,smul_eq_mul,ciiReval,ciiSwap,ciiColorMinor,ciiColor,LinearMap.coe_mk,AddHom.coe_mk,ciiRCoeff,ciiBlock,ciiPairR,ciiG]; apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
lemma cii_left_formula (a : ℍ) (ha : star a = -a) : (2:ℂ) • (ciiReval (ciiSumL a) : CiiQEval q) = (⟨a.imJ,-a.imK⟩ : ℂ) • ciiOmega 0 0 + (⟨0,a.imI⟩ : ℂ) • (ciiOmega 0 1 + ciiOmega 1 0) + (⟨a.imJ,a.imK⟩ : ℂ) • ciiOmega 1 1 := by
  have h : a.re = 0 := by have H := congrArg QuaternionAlgebra.re ha; simp at H; linarith
  funext x y
  simp only [ciiOmega,ciiReval,ciiSumL,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Complex.ofReal_sum,Finset.mul_sum,mul_add,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro i _; apply Complex.ext <;> simp [ciiColorMinor,ciiColor,ciiBlock,ciiG,Complex.mul_re,Complex.mul_im,h] <;> ring
lemma cii_symbol_color (j : Fin q) (x : CiiInput q) : ciiColor 0 (j,0) x + ciiColor 1 (j,1) x = 2 * (x (j,0) : ℂ) := by apply Complex.ext <;> simp [ciiColor,ciiBlock,rowPack]; ring
end CartanClassicalInstantonSymbols
