import Lemmas.SRNormDistrib
open scoped Classical
noncomputable section
variable (F : Type) [Field F] [Fintype F]
def srDelta (s : F) : ℤ := (if s=0 then (Fintype.card F:ℤ) else 0)-1

theorem srNormIntegral (K : Type) [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (k d : F) :
  (∑ x : K, srDelta F (k*Algebra.norm F x+d)) = (if k=0 then (Fintype.card F:ℤ)^2 else -(Fintype.card F:ℤ))*srDelta F d := by
  classical
  have hK : Fintype.card K = Fintype.card F^2 := by rw [Module.card_eq_pow_finrank (K:=F),hd]
  by_cases hk : k=0
  · simp [hk,hK]
  simp only [hk,ite_false]
  let c := -d/k
  have eqn (x : K) : k*Algebra.norm F x+d=0 ↔ Algebra.norm F x = c := by dsimp [c]; rw [eq_div_iff hk]; constructor <;> intro H <;> linear_combination H
  have hz : c=0 ↔ d=0 := by simp [c,hk]
  simp only [srDelta,Finset.sum_sub_distrib,eqn, Finset.sum_ite, Finset.sum_const_zero,add_zero,Finset.sum_const, nsmul_eq_mul,Finset.card_univ, mul_one, srNormDistribution F K hd, hK, hz]
  split_ifs <;> push_cast <;> ring

theorem srDeltaUniform (k d : F) (hk : k ≠ 0) : ∑ x : F, srDelta F (k*x+d)=0 := by
  classical
  have hx (x : F) : k*x+d=0 ↔ x= -d/k := by rw [eq_div_iff hk]; constructor <;> intro H <;> linear_combination H
  simp only [srDelta,Finset.sum_sub_distrib,hx,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,sub_self]
