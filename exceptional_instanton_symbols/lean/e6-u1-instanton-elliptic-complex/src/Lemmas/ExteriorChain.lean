import Lemmas.Frozen
namespace E6InstantonComplex

private def singletonTuple (i : Fin 54) : IncTuple 1 := ⟨fun _ => i, by intro a b hab; omega⟩
private def dropTuple {k : ℕ} (t : IncTuple (k+1)) (j : Fin (k+1)) : IncTuple k := ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
private def emptyTuple : IncTuple 0 := ⟨Fin.elim0, by intro a; exact Fin.elim0 a⟩

private theorem atOne (ω : Form 1) (t : IncTuple 1) : ω t = ω (singletonTuple (t.1 0)) := by
  apply congrArg (fun a : IncTuple 1 => ω a)
  apply Subtype.ext
  funext j
  fin_cases j
  rfl

private theorem wedgeOneCoord (ξ : V) (ω : Form 1) (t : IncTuple 2) :
  wedge1 ξ ω t = ξ (t.1 0) * ω (singletonTuple (t.1 1)) - ξ (t.1 1) * ω (singletonTuple (t.1 0)) := by
  change (∑ j : Fin 2, (-1 : ℝ) ^ (j : ℕ) * ξ (t.1 j) * ω (dropTuple t j)) = _
  rw [Fin.sum_univ_two, atOne ω (dropTuple t 0), atOne ω (dropTuple t 1)]
  change (-1 : ℝ)^0 * ξ (t.1 0) * ω (singletonTuple (t.1 1)) + (-1 : ℝ)^1 * ξ (t.1 1) * ω (singletonTuple (t.1 0)) = _
  ring

private theorem wedgeZeroCoord (ξ : V) (ω : Form 0) (t : IncTuple 1) :
    wedge1 ξ ω t = ξ (t.1 0) * ω emptyTuple := by
  change (∑ j : Fin 1, (-1 : ℝ) ^ (j : ℕ) * ξ (t.1 j) * ω (dropTuple t j)) = _
  rw [Fin.sum_univ_one, Subsingleton.elim (dropTuple t 0) emptyTuple]
  simp

private theorem squareZero (ξ : V) (ω : Form 0) : wedge1 ξ (wedge1 ξ ω) = 0 := by
  ext t
  change wedge1 ξ (wedge1 ξ ω) t = 0
  rw [wedgeOneCoord ξ (wedge1 ξ ω) t, wedgeZeroCoord ξ ω (singletonTuple (t.1 1)), wedgeZeroCoord ξ ω (singletonTuple (t.1 0))]
  change ξ (t.1 0) * (ξ (t.1 1) * ω emptyTuple) - ξ (t.1 1) * (ξ (t.1 0) * ω emptyTuple) = 0
  ring

private theorem squareOne (ξ : V) (ω : Form 1) : wedge1 ξ (wedge1 ξ ω) = 0 := by
  ext t
  change (∑ j : Fin 3, (-1 : ℝ) ^ (j : ℕ) * ξ (t.1 j) * wedge1 ξ ω (dropTuple t j)) = 0
  simp only [Fin.sum_univ_three, wedgeOneCoord]
  let a := ξ (t.1 0)
  let b := ξ (t.1 1)
  let c := ξ (t.1 2)
  let u := ω (singletonTuple (t.1 0))
  let v := ω (singletonTuple (t.1 1))
  let w := ω (singletonTuple (t.1 2))
  change (-1 : ℝ)^0*a*(b*w-c*v) + (-1 : ℝ)^1*b*(a*w-c*u) + (-1 : ℝ)^2*c*(a*v-b*u) = 0
  ring

theorem chainLeft (ξ : V) : (d0 ξ).range ≤ (d1 ξ).ker ∧ (d1 ξ).range ≤ (d2 ξ).ker := by
  constructor
  · rintro _ ⟨ω, rfl⟩
    change Q2.orthogonalProjectionOnto (wedge1 ξ (wedge1 ξ ω)) = 0
    rw [squareZero, map_zero]
  · rintro _ ⟨ω, rfl⟩
    let x := wedge1 ξ ω
    change Q3.orthogonalProjectionOnto (wedge1 ξ (Q2.starProjection x)) = 0
    apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    apply W3.le_orthogonal_orthogonal
    have hr : x - Q2.starProjection x ∈ e6u1Subspace := by
      simpa only [Q2, Submodule.orthogonal_orthogonal] using (Submodule.sub_starProjection_mem_orthogonal (K := Q2) x)
    have hw : wedge1 ξ (x - Q2.starProjection x) ∈ W3 :=
      Submodule.subset_span ⟨ξ, _, hr, rfl⟩
    rw [map_sub, show wedge1 ξ x = 0 from squareOne ξ ω, zero_sub] at hw
    simpa only [neg_neg] using W3.neg_mem hw

end E6InstantonComplex
