import Lemmas.IcoBase
open SpectralTuranIcosahedron
open scoped Classical

theorem icoFiniteRayleigh {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) : (∃ y : Fin n → ℝ, normSq y = 1 ∧ quadForm G y = icoRad G) ∧ ∀ x : Fin n → ℝ, quadForm G x ≤ icoRad G * normSq x := by
  classical
  let S : Set (Fin n → ℝ) := {x | normSq x = 1}
  have hnorm : Continuous (@normSq n) := by
    unfold normSq
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).pow 2)
  have hquad : Continuous (quadForm G) := by
    unfold quadForm
    apply continuous_finsetSum _; intro i _
    apply continuous_finsetSum _; intro j _
    by_cases h : G.Adj i j <;> simp only [h, ↓reduceIte] <;> fun_prop
  have hcoord (x : Fin n → ℝ) (i : Fin n) : (x i)^2 ≤ normSq x :=
    Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hS : IsCompact S := by
    apply (isCompact_univ_pi (s := fun _ : Fin n => Set.Icc (-1 : ℝ) 1) (fun _ => isCompact_Icc)).of_isClosed_subset (isClosed_eq hnorm continuous_const)
    intro x hx
    apply Set.mem_univ_pi.mpr
    intro i
    change normSq x = 1 at hx
    have hi := hcoord x i
    change -1 ≤ x i ∧ x i ≤ 1
    constructor <;> nlinarith
  let i₀ : Fin n := ⟨0, hn⟩
  have hne : S.Nonempty := by
    refine ⟨fun i => if i = i₀ then 1 else 0, ?_⟩
    change (∑ i : Fin n, ((if i = i₀ then 1 else 0) : ℝ)^2) = 1
    simp [ite_pow]
  obtain ⟨y, hy, hm⟩ := hS.exists_isMaxOn hne hquad.continuousOn
  have hgreat : IsGreatest {r : ℝ | ∃ x : Fin n → ℝ, normSq x = 1 ∧ quadForm G x = r} (quadForm G y) := by
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    exact hm hx
  have hr : icoRad G = quadForm G y := hgreat.csSup_eq
  refine ⟨⟨y, hy, hr.symm⟩, ?_⟩
  intro x
  by_cases hx : normSq x = 0
  · have hzero (i : Fin n) : x i = 0 := by nlinarith [hcoord x i, sq_nonneg (x i)]
    simp [quadForm, hzero, hx]
  have hxpos := lt_of_le_of_ne (icoNormSqNonneg x) (Ne.symm hx)
  let a := Real.sqrt (normSq x)
  have ha : a^2 = normSq x := Real.sq_sqrt hxpos.le
  have hu : normSq (fun i => x i / a) = 1 := by
    simp only [normSq, div_pow, ← Finset.sum_div]
    change normSq x / a^2 = 1
    rw [ha, div_self hx]
  have hq : quadForm G (fun i => x i / a) = quadForm G x / a^2 := by
    unfold quadForm
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    by_cases hij : G.Adj i j <;> simp [hij, div_mul_div_comm, pow_two]
  have hupper : quadForm G (fun i => x i / a) ≤ quadForm G y := hm hu
  rw [hq, ha, ← hr] at hupper
  exact (div_le_iff₀ hxpos).mp hupper
