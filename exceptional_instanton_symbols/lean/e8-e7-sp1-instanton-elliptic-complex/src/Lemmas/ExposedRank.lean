import Lemmas.SplitModel
namespace E8E7Sp1InstantonComplex
noncomputable section
open Filter Topology
private theorem eventually_finrank_range_ge {𝕜 V W α : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup V] [Module 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W] {l : Filter α} (f : α → V →ₗ[𝕜] W) (g : V →ₗ[𝕜] W) (h : ∀ v, Tendsto (fun a => f a v) l (𝓝 (g v))) : ∀ᶠ a in l, Module.finrank 𝕜 (LinearMap.range g) ≤ Module.finrank 𝕜 (LinearMap.range (f a)) := by
  classical
  let B := Module.finBasis 𝕜 (LinearMap.range g)
  choose v hv using fun i => (B i).property
  have hli : LinearIndependent 𝕜 (fun i => g (v i)) := by
    rw [show (fun i => g (v i)) = g.range.subtype ∘ B from funext hv]
    exact B.linearIndependent.map' g.range.subtype (Submodule.ker_subtype _)
  have ht := tendsto_pi_nhds.mpr (fun i => h (v i))
  have he : ∀ᶠ a in l, LinearIndependent 𝕜 (fun i => f a (v i)) := ht (isOpen_setOfPred_linearIndependent.mem_nhds hli)
  filter_upwards [he] with a ha
  have hi : LinearIndependent 𝕜 (fun i => (f a).rangeRestrict (v i)) := LinearIndependent.of_comp (f a).range.subtype ha
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
private def orbitTotal (m : Fin 112) {k : ℕ} (u : IncTuple k) := ∑ i, distance m (u.1 i)
private def orbitCV (m : Fin 112) (a : ℂ) (x : CV) : CV := fun i => a ^ distance m i * x i
private def orbitDiag (m : Fin 112) (a : ℂ) (k : ℕ) : CF k →ₗ[ℂ] CF k where
  toFun x t := a ^ orbitTotal m t * x t
  map_add' x y := by ext t; simp [mul_add]
  map_smul' c x := by ext t; simp [mul_left_comm]
private theorem orbitDiag_wedge (m : Fin 112) (a : ℂ) (k : ℕ) (x : CV) (u : CF k) : orbitDiag m a _ (cwedge k x u) = cwedge k (orbitCV m a x) (orbitDiag m a k u) := by
  funext t
  change a ^ orbitTotal m t * (∑ j : Fin (k+1), _) = ∑ j : Fin (k+1), _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  unfold orbitTotal
  rw [Fin.sum_univ_succAbove (fun i => distance m (t.1 i)) j, pow_add]
  simp [orbitCV, orbitDiag, orbitTotal, mul_comm, mul_assoc, mul_left_comm]
private theorem orbitDiag_mem_ideal (hh : Homog) (m : Fin 112) (a : ℂ) : ∀ (k : ℕ) (u : CF k), u ∈ splitIdeal false k → orbitDiag m a k u ∈ splitIdeal false k
  | 0, u, hu => by rw [show u = 0 from (Submodule.mem_bot ℂ).mp hu, map_zero]; exact (splitIdeal false 0).zero_mem
  | 1, u, hu => by rw [show u = 0 from (Submodule.mem_bot ℂ).mp hu, map_zero]; exact (splitIdeal false 1).zero_mem
  | 2, u, hu => by
    change u ∈ Submodule.span ℂ {z | ∃ g : Fin 136, (false = false ∨ g.val < 133) ∧ z = splitForm g} at hu
    induction hu using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨g, _, rfl⟩ := hv
      by_cases hg : ∃ t, splitForm g t ≠ 0
      · obtain ⟨t, ht⟩ := hg
        have he : orbitDiag m a 2 (splitForm g) = (a ^ orbitTotal m t) • splitForm g := by
          funext s
          change a ^ orbitTotal m s * splitForm g s = a ^ orbitTotal m t * splitForm g s
          by_cases hs : splitForm g s = 0
          · simp [hs]
          · rw [show orbitTotal m s = orbitTotal m t from hh m g s t hs ht]
        rw [he]
        exact (splitIdeal false 2).smul_mem _ (Submodule.subset_span ⟨g, Or.inl rfl, rfl⟩)
      · rw [show splitForm g = 0 from funext (fun t => not_ne_iff.mp (fun h => hg ⟨t,h⟩))]
        simp
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using (splitIdeal false 2).add_mem hx hy
    | smul r x _ hx => simpa only [map_smul] using (splitIdeal false 2).smul_mem r hx
  | n+3, u, hu => by
    change u ∈ Submodule.span ℂ {z | ∃ (x : CV) (v : CF (n+2)), v ∈ splitIdeal false (n+2) ∧ z = cwedge (n+2) x v} at hu
    induction hu using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨x,v,hv,rfl⟩ := hz
      rw [orbitDiag_wedge]
      apply Submodule.subset_span
      exact ⟨_,_,orbitDiag_mem_ideal hh m a (n+2) v hv,rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa only [map_add] using (splitIdeal false (n+3)).add_mem hx hy
    | smul r x _ hx => simpa only [map_smul] using (splitIdeal false (n+3)).smul_mem r hx
private theorem eventually_splitRank_ge {α : Type*} {l : Filter α} (k : ℕ) (x : α → CV) (y : CV) (h : Tendsto x l (𝓝 y)) : ∀ᶠ a in l, splitRank k y ≤ splitRank k (x a) := by
  classical
  let I := splitIdeal false (k+1)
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
private theorem orbitDiag_inv (m : Fin 112) {a : ℂ} (ha : a ≠ 0) {k : ℕ} (u : CF k) : orbitDiag m a k (orbitDiag m a⁻¹ k u) = u := by
  funext t
  change a ^ _ * (a⁻¹ ^ _ * u t) = u t
  rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero _ ha)]
private theorem orbit_splitRank_le (hh : Homog) (m : Fin 112) {a : ℂ} (ha : a ≠ 0) (k : ℕ) (x : CV) : splitRank k (orbitCV m a x) ≤ splitRank k x := by
  let I := splitIdeal false (k+1)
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
  exact congrArg (fun P : Submodule ℂ (CF (k+1)) => Module.finrank ℂ ↥(splitIdeal false (k+1) ⊔ P) - Module.finrank ℂ (splitIdeal false (k+1))) he
/-- Along the exposing diagonal orbit, the rank can only drop at the supported axis. -/
theorem exposed_rank (hh : Homog) (sep : ∀ m i, distance m i = 0 ↔ i = m) (k : ℕ) (x : CV) (m : Fin 112) (hx : x m ≠ 0) : splitRank k (axis m) ≤ splitRank k x := by
  have h0 : orbitCV m 0 x = x m • axis m := by
    funext i
    by_cases hi : i = m
    · subst i
      have hw : distance m m = 0 := (sep m m).2 rfl
      simp [orbitCV, hw, axis]
    · have hpos : distance m i ≠ 0 := (sep m i).not.mpr hi
      simp [orbitCV, hpos, axis, hi]
  have hc : Continuous (fun t : ℝ => orbitCV m (t:ℂ) x) := by
    apply continuous_pi
    intro i
    change Continuous (fun t : ℝ => (t:ℂ) ^ distance m i * x i)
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
end E8E7Sp1InstantonComplex
