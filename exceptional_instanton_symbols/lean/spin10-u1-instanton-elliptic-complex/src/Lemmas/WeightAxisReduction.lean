import Lemmas.WeightRankSemicont
namespace Spin10InstantonComplex
open Filter Topology
noncomputable section

theorem splitGrow_smul_ne (k : ℕ) {c : ℂ} (hc : c ≠ 0) (z : CV) : splitGrow k (c • z) = splitGrow k z := by
  have hw : cwedge k (c • z) = c • cwedge k z := by
    ext w t
    simp [cwedge, Finset.mul_sum, mul_assoc, mul_left_comm]
  have hh : (cwedge k (c • z)).range = (cwedge k z).range := (congrArg LinearMap.range hw).trans (LinearMap.range_smul _ _ hc)
  have ha : splitAug k (c • z) = splitAug k z := congrArg (fun S : Submodule ℂ (CF (k+1)) => splitIdeal (k+1) ⊔ S) hh
  exact congrArg (fun S : Submodule ℂ (CF (k+1)) => Module.finrank ℂ S - Module.finrank ℂ (splitIdeal (k+1))) ha

theorem weightMask_le (k : ℕ) (p : Fin 5) (b : Bool) (z : CV)
    (hinv : ∀ (v : CV), splitGrow k (fun j => (if splitWeight j p = b then (2:ℂ) else 1) * v j) = splitGrow k v) :
    splitGrow k (fun j => if splitWeight j p = b then z j else 0) ≤ splitGrow k z := by
  let masked : CV := fun j => if splitWeight j p = b then z j else 0
  let seq (n : ℕ) : CV := fun j => if splitWeight j p = b then z j else 0.5 ^ n * z j
  have he (n : ℕ) : splitGrow k (seq n) = splitGrow k z := by
    induction n with
    | zero => convert (rfl : splitGrow k z = splitGrow k z) using 1; congr 1; ext j; simp [seq]
    | succ n ih =>
      have hn : (2:ℂ) • seq (n+1) = fun j => (if splitWeight j p = b then (2:ℂ) else 1) * seq n j := by
        ext j
        by_cases h : splitWeight j p = b <;> simp [seq, h, pow_succ]
        ring
      rw [← splitGrow_smul_ne k (c := (2:ℂ)) (by norm_num) (seq (n+1)), hn, hinv, ih]
  have ht : Tendsto seq atTop (𝓝 masked) := by
    apply tendsto_pi_nhds.mpr
    intro j
    by_cases h : splitWeight j p = b
    · simp [seq, masked, h]
    · have hlim := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (0.5:ℂ)) (by norm_num)
      simpa [seq, masked, h] using hlim.mul_const (z j)
  obtain ⟨n, hn⟩ := (ht.eventually (splitGrow_lowerSemicont k masked)).exists
  exact (show splitGrow k masked ≤ splitGrow k z from hn.trans_eq (he n))

theorem weightAxis_le (k : ℕ) (z : CV) (a : Fin 32) (ha : z a ≠ 0)
    (hinv : ∀ (v : CV) (p : Fin 5) (b : Bool), splitGrow k (fun j => (if splitWeight j p = b then (2:ℂ) else 1) * v j) = splitGrow k v) : splitGrow k (axis a) ≤ splitGrow k z := by
  classical
  let res (s : Finset (Fin 5)) : CV := fun j => if ∀ p ∈ s, splitWeight j p = splitWeight a p then z j else 0
  have hh (s : Finset (Fin 5)) : splitGrow k (res s) ≤ splitGrow k z := by
    induction s using Finset.induction_on with
    | empty =>
      have he : res ∅ = z := by ext; simp [res]
      rw [he]
    | @insert p s hp ih =>
      have he : res (insert p s) = fun j => if splitWeight j p = splitWeight a p then res s j else 0 := by
        ext j
        by_cases h : splitWeight j p = splitWeight a p <;> simp [res, h]
      rw [he]
      exact (weightMask_le k p (splitWeight a p) (res s) (fun v => hinv v _ _)).trans ih
  have he : res Finset.univ = z a • axis a := by
    ext j
    by_cases h : j = a
    · subst j; simp [res, axis]
    · have hn : ¬ ∀ p, splitWeight j p = splitWeight a p := fun h' => h (split_weight_injective (funext h'))
      simp [res, axis, h, hn]
  simpa only [he, splitGrow_smul_ne k ha] using hh Finset.univ
end
end Spin10InstantonComplex
