import Lemmas.Hamming
import Lemmas.OrbitRankSemi
import Lemmas.OrbitDiag
import Lemmas.OrbitMask
namespace E8So16InstantonComplex
noncomputable section
open Filter Topology
/-- Use an augmented map, so no topology on the exterior quotient is needed. -/
theorem eventually_splitRank_ge {α : Type*} {l : Filter α} (k : ℕ) (x : α → CV) (y : CV) (h : Tendsto x l (𝓝 y)) : ∀ᶠ a in l, splitRank k y ≤ splitRank k (x a) := by
  classical
  let I := splitIdeal (k+1)
  let F (z : CV) := I.subtype.coprod (cwedge k z)
  have hr (z : CV) : LinearMap.range (F z) = I ⊔ LinearMap.range (cwedge k z) := by simp [F, LinearMap.range_coprod]
  have hc (v : I × CF k) : Continuous (fun z => F z v) := by
    apply continuous_pi
    intro t
    change Continuous (fun z : CV => (v.1 : CF (k+1)) t + ∑ j : Fin (k+1), (-1:ℂ) ^ (j:ℕ) * z (t.1 j) * v.2 ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩)
    fun_prop
  have he := eventually_finrank_range_ge (fun a => F (x a)) (F y) (fun v => (hc v).continuousAt.tendsto.comp h)
  filter_upwards [he] with a ha
  rw [hr, hr] at ha
  exact Nat.sub_le_sub_right ha _
private theorem orbitDiag_inv (m : Fin 128) {a : ℂ} (ha : a ≠ 0) {k : ℕ} (u : CF k) : orbitDiag m a k (orbitDiag m a⁻¹ k u) = u := by
  funext t
  change a ^ _ * (a⁻¹ ^ _ * u t) = u t
  rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ ha)]
theorem orbit_splitRank_le (hh : HammingHomogeneous) (m : Fin 128) {a : ℂ} (ha : a ≠ 0) (k : ℕ) (x : CV) : splitRank k (orbitCV m a x) ≤ splitRank k x := by
  let I := splitIdeal (k+1)
  let D := orbitDiag m a (k+1)
  let P := I ⊔ LinearMap.range (cwedge k x)
  have hs : I ⊔ LinearMap.range (cwedge k (orbitCV m a x)) ≤ P.map D := by
    apply sup_le
    · intro u hu
      refine ⟨orbitDiag m a⁻¹ _ u, Submodule.mem_sup_left (orbitDiag_mem_ideal hh m _ _ _ hu), orbitDiag_inv m ha u⟩
    · rintro _ ⟨v,rfl⟩
      refine ⟨cwedge k x (orbitDiag m a⁻¹ k v), Submodule.mem_sup_right (LinearMap.mem_range_self _ _), ?_⟩
      change orbitDiag m a _ _ = _
      rw [orbitDiag_wedge, orbitDiag_inv m ha]
  exact Nat.sub_le_sub_right ((Submodule.finrank_mono hs).trans (Submodule.finrank_map_le D P)) _
private theorem orbit_smul_rank {c : ℂ} (hc : c ≠ 0) (k : ℕ) (x : CV) : splitRank k (c • x) = splitRank k x := by
  have hw : cwedge k (c • x) = c • cwedge k x := by
    ext u t
    change (∑ j : Fin (k+1), _) = c * ∑ j : Fin (k+1), _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp [mul_left_comm,mul_assoc]
  have he := (congrArg LinearMap.range hw).trans (LinearMap.range_smul _ _ hc)
  exact congrArg (fun P : Submodule ℂ (CF (k+1)) => Module.finrank ℂ ↥(splitIdeal (k+1) ⊔ P) - Module.finrank ℂ (splitIdeal (k+1))) he
/-- Degeneration to the supported axis is valid for every complex covector, in every degree. -/
theorem exposed_rank (hh : HammingHomogeneous) (k : ℕ) (x : CV) (m : Fin 128) (hx : x m ≠ 0) : splitRank k (axis m) ≤ splitRank k x := by
  have h0 : orbitCV m 0 x = x m • axis m := by
    funext i
    by_cases hi : i = m
    · subst i
      have hw : orbitWeight m m = 0 := (orbit_distance_zero_iff m m).2 rfl
      simp [orbitCV, hw, axis]
    · have hpos : orbitWeight m i ≠ 0 := (orbit_distance_zero_iff i m).not.mpr hi
      simp [orbitCV, hpos, axis, hi]
  have hc : Continuous (fun t : ℝ => orbitCV m (t:ℂ) x) := by
    apply continuous_pi
    intro i
    change Continuous (fun t : ℝ => (t:ℂ) ^ orbitWeight m i * x i)
    fun_prop
  have ht : Tendsto (fun t : ℝ => orbitCV m (t:ℂ) x) (𝓝[>] 0) (𝓝 (x m • axis m)) := by
    rw [← h0]
    simpa only [Complex.ofReal_zero] using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have he := eventually_splitRank_ge k _ _ ht
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hrt, hpos⟩ := (he.and hp).exists
  rw [orbit_smul_rank hx] at hrt
  exact hrt.trans (orbit_splitRank_le hh m (Complex.ofReal_ne_zero.mpr hpos.ne') k x)
end
end E8So16InstantonComplex
