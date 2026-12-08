import Lemmas.GradedSucc
namespace F4Sp3Sp1InstantonComplex
private lemma gen_piece (g : Fin 24) (w : ℤ) : piece w (splitForm g) ∈ C2a := by
  have hm (u : Fin 24) : splitForm u ∈ C2a := Submodule.subset_span ⟨u,rfl⟩
  have supp (t : IncTuple 2) := (weight_pair_cert g (t.val 0) (t.val 1) (t.property (by decide : (0 : Fin 2) < 1))).1
  have hh : piece (whi g) (splitForm g) = (2:ℂ)⁻¹ • (splitForm g + (wsign g : ℂ) • splitForm (wpartner g)) := by
    ext t
    have H := (weight_pair_cert g (t.val 0) (t.val 1) (t.property (by decide : (0 : Fin 2) < 1))).2
    simp only [piece,LinearMap.coe_mk,AddHom.coe_mk,Fin.sum_univ_two,Pi.smul_apply,Pi.add_apply,splitForm,smul_eq_mul]
    by_cases h : wt (t.val 0) + wt (t.val 1) = whi g
    · simp only [h,ite_true] at H ⊢
      have H' := congrArg (Int.cast : ℤ → ℂ) H
      push_cast at H'; linear_combination H' / 2
    · simp only [h,ite_false] at H ⊢
      have H' := congrArg (Int.cast : ℤ → ℂ) H
      push_cast at H'; linear_combination H' / 2
  have hhmem : piece (whi g) (splitForm g) ∈ C2a := hh ▸ C2a.smul_mem _ (C2a.add_mem (hm _) (C2a.smul_mem _ (hm _)))
  by_cases hp : w = whi g
  · simpa [hp] using hhmem
  by_cases hn : w = -whi g
  · have hcomp : piece w (splitForm g) = splitForm g - piece (whi g) (splitForm g) := by
      ext t
      simp [piece,Fin.sum_univ_two,splitForm]
      rcases supp t with h|h|h <;> simp_all <;> grind
    exact hcomp ▸ C2a.sub_mem (hm g) hhmem
  · have hz : piece w (splitForm g) = 0 := by
      ext t; simp [piece,Fin.sum_univ_two,splitForm]; rcases supp t with h|h|h <;> simp_all <;> grind
    rw [hz]; exact C2a.zero_mem
theorem split_grading : Function.Injective wt ∧ Graded C2a ∧ Graded C3a ∧ Graded C4a := by
  have g : Graded C2a := by
    intro a ha w
    suffices h : C2a ≤ C2a.comap (piece w) from h ha
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩; exact gen_piece j w
  exact ⟨by change ∀ ⦃i j : Fin 28⦄, wt i = wt j → i = j; decide +kernel,g,graded_succ C2a g,graded_succ C3a (graded_succ C2a g)⟩
end F4Sp3Sp1InstantonComplex
