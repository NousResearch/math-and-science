import Lemmas.SplitModel
namespace E8So16InstantonComplex
noncomputable section
open Filter Topology
def orbitWeight (m : Fin 128) (i : Fin 128) := pop8 (splitMask i ^^^ splitMask m)
def orbitTotal (m : Fin 128) {k : ℕ} (u : IncTuple k) := ∑ i, orbitWeight m (u.1 i)
def orbitCV (m : Fin 128) (a : ℂ) (x : CV) : CV := fun i => a ^ orbitWeight m i * x i
def orbitDiag (m : Fin 128) (a : ℂ) (k : ℕ) : CF k →ₗ[ℂ] CF k where
  toFun x t := a ^ orbitTotal m t * x t
  map_add' x y := by ext t; simp [mul_add]
  map_smul' c x := by ext t; simp [mul_left_comm]
theorem orbitDiag_wedge (m : Fin 128) (a : ℂ) (k : ℕ) (x : CV) (u : CF k) : orbitDiag m a _ (cwedge k x u) = cwedge k (orbitCV m a x) (orbitDiag m a k u) := by
  funext t
  change a ^ orbitTotal m t * (∑ j : Fin (k+1), _) = ∑ j : Fin (k+1), _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold orbitTotal
  rw [Fin.sum_univ_succAbove (fun i => orbitWeight m (t.1 i)) j, pow_add]
  simp [orbitCV, orbitDiag, orbitTotal, mul_comm, mul_assoc, mul_left_comm]
theorem orbitDiag_mem_ideal (hh : HammingHomogeneous) (m : Fin 128) (a : ℂ) : ∀ (k : ℕ) (u : CF k), u ∈ splitIdeal k → orbitDiag m a k u ∈ splitIdeal k
  | 0, u, hu => by rw [show u = 0 from (Submodule.mem_bot ℂ).mp hu, map_zero]; exact (splitIdeal 0).zero_mem
  | 1, u, hu => by rw [show u = 0 from (Submodule.mem_bot ℂ).mp hu, map_zero]; exact (splitIdeal 1).zero_mem
  | 2, u, hu => by
    change u ∈ Submodule.span ℂ (Set.range splitForm) at hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g, rfl⟩ := hv
      by_cases hg : ∃ t, splitForm g t ≠ 0
      · obtain ⟨t, ht⟩ := hg
        have he : orbitDiag m a 2 (splitForm g) = (a ^ orbitTotal m t) • splitForm g := by
          funext s
          change a ^ orbitTotal m s * splitForm g s = a ^ orbitTotal m t * splitForm g s
          by_cases hs : splitForm g s = 0
          · simp [hs]
          · rw [show orbitTotal m s = orbitTotal m t from hh m g s t hs ht]
        rw [he]
        exact (splitIdeal 2).smul_mem _ (Submodule.subset_span ⟨g,rfl⟩)
      · rw [show splitForm g = 0 from funext (fun t => not_ne_iff.mp (fun h => hg ⟨t,h⟩))]
        simp
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using (splitIdeal 2).add_mem hx hy
    | smul r x _ hx => simpa only [map_smul] using (splitIdeal 2).smul_mem r hx
  | n+3, u, hu => by
    change u ∈ Submodule.span ℂ {z | ∃ (x : CV) (v : CF (n+2)), v ∈ splitIdeal (n+2) ∧ z = cwedge (n+2) x v} at hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x,v,hv,rfl⟩ := hz
      rw [orbitDiag_wedge]
      apply Submodule.subset_span
      exact ⟨_,_,orbitDiag_mem_ideal hh m a (n+2) v hv,rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using (splitIdeal (n+3)).add_mem hx hy
    | smul r x _ hx => simpa only [map_smul] using (splitIdeal (n+3)).smul_mem r hx
end
end E8So16InstantonComplex
