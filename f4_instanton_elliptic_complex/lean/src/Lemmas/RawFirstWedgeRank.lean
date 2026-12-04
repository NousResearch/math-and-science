import Lemmas.F4Projector
import Lemmas.FormDimensions
namespace F4InstantonComplex
private def diOne (i : Fin 26) : IncTuple 1 := ⟨fun _ => i, fun a b h => False.elim (by omega)⟩
private def diDel (t : IncTuple 2) (j : Fin 2) : IncTuple 1 := ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
private theorem diDel_eq (t : IncTuple 2) (j : Fin 2) : diDel t j = diOne (t.1 (j.succAbove 0)) := by apply Subtype.ext; funext i; fin_cases i; rfl
private theorem diWedge (ξ : V) (w : Form 1) (t : IncTuple 2) : wedge1 ξ w t = ξ (t.1 0)*w (diOne (t.1 1)) - ξ (t.1 1)*w (diOne (t.1 0)) := by
  change (∑ j : Fin 2, (-1:ℝ)^j.val * ξ (t.val j) * w (diDel t j)) = _
  rw [Fin.sum_univ_two]; simp [diDel_eq, sub_eq_add_neg, Fin.succAbove]
theorem raw_first_wedge_rank (ξ : V) (hn : ξ ≠ 0) : Module.finrank ℝ (LinearMap.range (wedge1 (k:=1) ξ)) = 25 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i : Fin 26, ξ i ≠ 0 := by by_contra! h; exact hn (by ext i; exact h i)
  let v : Form 1 := (EuclideanSpace.equiv (IncTuple 1) ℝ).symm fun q => ξ (q.val 0)
  have hv : v ≠ 0 := fun e => hi (congrArg (fun z : Form 1 => z (diOne i)) e)
  have hk : LinearMap.ker (wedge1 (k:=1) ξ) = Submodule.span ℝ {v} := by
    apply le_antisymm
    · intro x hx
      have H (a b : Fin 26) (hab : a < b) : ξ a*x (diOne b) = ξ b*x (diOne a) := by
        let t := pairCodeEquiv.symm ⟨(a,b),hab⟩
        apply sub_eq_zero.mp
        exact (diWedge ξ x t).symm.trans (congrArg (fun z : Form 2 => z t) (LinearMap.mem_ker.mp hx))
      have He (j : Fin 26) : ξ i*x (diOne j) = ξ j*x (diOne i) := by rcases lt_trichotomy i j with l|r|l; exact H i j l; rw [r]; exact (H j i l).symm
      apply Submodule.mem_span_singleton.mpr
      refine ⟨x (diOne i)/ξ i, ?_⟩
      ext t
      have ht : t = diOne (t.val 0) := by apply Subtype.ext; funext j; fin_cases j; rfl
      change (x (diOne i)/ξ i) * ξ (t.val 0) = x t
      have he := He (t.val 0)
      rw [← ht] at he
      field_simp [hi]; linarith
    · apply Submodule.span_le.mpr
      rintro y (rfl : y = v)
      apply LinearMap.mem_ker.mpr
      ext t; rw [diWedge]; change ξ (t.val 0)*ξ (t.val 1) - ξ (t.val 1)*ξ (t.val 0) = 0; ring
  have hh := (wedge1 (k:=1) ξ).finrank_range_add_finrank_ker
  rw [hk,finrank_span_singleton hv,form_dimensions] at hh
  norm_num at hh; omega
end F4InstantonComplex
