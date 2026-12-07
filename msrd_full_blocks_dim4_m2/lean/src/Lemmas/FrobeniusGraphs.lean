import Mathlib

theorem srFrobGraph (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K] (hd : Module.finrank F K = 2) (f : K →ₗ[F] K) : ∃ a b : K, ∀ x : K, f x = b*x+a*x^(Fintype.card F) := by
  classical
  let σ : K →ₐ[F] K := FiniteField.frobeniusAlgHom F K
  have hσ : σ ≠ 1 := by
    intro h
    have ho : orderOf σ = 2 := (FiniteField.orderOf_frobeniusAlgHom F K).trans hd
    rw [h, orderOf_one] at ho
    contradiction
  let e (i : Bool) : K →ₐ[F] K := if i then 1 else σ
  have hi : Function.Injective e := by
    intro i j h
    cases i <;> cases j <;> simp_all [e]
  have li := (linearIndependent_algHom_toLinearMap F K K).comp e hi
  have hc : Fintype.card Bool = Module.finrank K (K →ₗ[F] K) := by
    rw [Fintype.card_bool, Module.finrank_linearMap_self, hd]
  let B := basisOfLinearIndependentOfCardEqFinrank li hc
  have coeB : ⇑B = AlgHom.toLinearMap ∘ e := coe_basisOfLinearIndependentOfCardEqFinrank li hc
  refine ⟨B.repr f false, B.repr f true, fun x => ?_⟩
  have h := B.sum_repr f
  rw [Fintype.sum_bool, coeB] at h
  exact LinearMap.congr_fun h.symm x
