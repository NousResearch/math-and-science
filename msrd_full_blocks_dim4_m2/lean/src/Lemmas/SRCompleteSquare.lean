import Lemmas.SRHermitianBaseFree
open scoped Classical
noncomputable section
variable (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
local notation "N" => Algebra.norm F (S:=K)
local notation "T" => Algebra.trace F K
local notation "σ" => FiniteField.frobeniusAlgHom F K
local notation "φ" => algebraMap F K

theorem srTraceLift (hd : Module.finrank F K=2) (x : K) : φ (T x)=x+σ x := by
  simpa [hd,Finset.sum_range_succ,Nat.card_eq_fintype_card] using FiniteField.algebraMap_trace_eq_sum_pow F K x

theorem srConjConj (hd : Module.finrank F K=2) (x : K) : σ (σ x)=x := by
  calc _ = x^(Fintype.card F ^ 2) := by simp [FiniteField.frobeniusAlgHom_apply,pow_two,pow_mul]
       _ = x := by rw [←hd, ←Module.card_eq_pow_finrank (K:=F) (V:=K),FiniteField.pow_card]

theorem srNormQuadratic (hd : Module.finrank F K=2) (x z t : K) : N (x-z*t) = N x - T ((σ x)*(z*t))+N z*N t := by
  apply (φ).injective
  simp only [map_add,map_sub,map_mul,srQuadNormMap F K hd,srTraceLift F K hd,pow_succ,←FiniteField.frobeniusAlgHom_apply F K,map_sub,map_mul,srConjConj F K hd]; ring

theorem srCompleteSquare (hd : Module.finrank F K=2) (k : F) (hk : k ≠ 0) (c x t : K) :
  k*N x-T ((σ x)*(c*t)) = k*N (x-(c/φ k)*t) - (N c/k)*N t := by
  rw [srNormQuadratic F K hd]
  apply (φ).injective
  have hφ : φ k ≠ 0 := (map_ne_zero φ).mpr hk
  simp only [map_add,map_sub,map_mul,map_div₀,srQuadNormMap F K hd,srTraceLift F K hd,pow_succ,←FiniteField.frobeniusAlgHom_apply F K,map_div₀,map_mul,AlgHom.commutes,srConjConj F K hd]; field_simp; ring
