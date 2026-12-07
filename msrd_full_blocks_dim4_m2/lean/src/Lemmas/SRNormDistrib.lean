import Mathlib
open scoped Classical
noncomputable section
variable (F K : Type) [Field F] [Fintype F] [Field K] [Fintype K] [Algebra F K]
theorem srNormDistribution (hd : Module.finrank F K = 2) (c : F) :
  (Finset.univ.filter fun z : K => Algebra.norm F z = c).card = if c=0 then 1 else Fintype.card F + 1 := by
  classical
  by_cases hc : c=0
  · subst c; simp only [Algebra.norm_eq_zero_iff,ite_true]; convert Finset.card_singleton (0:K) using 2; ext x; simp
  simp only [hc, ite_false]
  let f := Units.map (Algebra.norm F (S := K))
  let u := Units.mk0 c hc
  have sur : Function.Surjective f := FiniteField.unitsMap_norm_surjective F K
  have hu : ∀ (z : K), Algebra.norm F z = c → z ≠ 0 := by rintro _ hz rfl; exact hc (by simpa using hz.symm)
  let e : {z : K // Algebra.norm F z = c} ≃ (f ⁻¹' {u} : Set Kˣ) := {
    toFun := fun z => ⟨Units.mk0 z.val (hu _ z.property), Units.ext z.property⟩
    invFun := fun z => ⟨(z.val : K), congrArg Units.val (show f z.val=u from z.property)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => Subtype.ext (Units.ext rfl) }
  have he := Nat.card_congr (e.trans (MonoidHom.fiberEquivKerOfSurjective sur u))
  have hk := Subgroup.card_ker_mul_card_of_surjective sur
  have cardK : Fintype.card K = Fintype.card F ^ 2 := (Module.card_eq_pow_finrank (K:=F) (V:=K)).trans (by rw [hd])
  simp only [Nat.card_eq_fintype_card, Fintype.card_units,cardK] at hk
  rw [←Fintype.card_subtype,←Nat.card_eq_fintype_card,he,Nat.card_eq_fintype_card]
  have hq := Fintype.one_lt_card (α := F)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < Fintype.card F - 1 by omega)
  rw [hk]; have ht : Fintype.card F-1+1=Fintype.card F := by omega
  have hh : 1 ≤ Fintype.card F ^ 2 := by nlinarith
  nlinarith [Nat.sub_add_cancel hh, congrArg (fun x : ℕ => x*(Fintype.card F+1)) ht]
