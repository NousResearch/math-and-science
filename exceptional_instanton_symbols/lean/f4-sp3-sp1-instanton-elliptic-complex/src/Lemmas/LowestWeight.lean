import Lemmas.SplitFull

namespace F4Sp3Sp1InstantonComplex
open Filter Topology
noncomputable section

private def lwWeight {m : ℕ} (u : IncTuple m) : ℤ := ∑ j, wt (u.val j)

private def lwDiag {m : ℕ} (f : ℤ → ℂ) : CF m →ₗ[ℂ] CF m where
  toFun a u := f (lwWeight u) * a u
  map_add' a b := by ext u; simp [mul_add]
  map_smul' c a := by ext u; simp [mul_left_comm]

/-- A diagonal multiplier depending only on total weight preserves every graded subspace. -/
private theorem lwDiag_mem {m : ℕ} (S : Submodule ℂ (CF m)) (hg : Graded S) (f : ℤ → ℂ) :
    S ≤ S.comap (lwDiag f) := by
  classical
  intro a ha
  let W := Finset.univ.image (@lwWeight m)
  let p (w : ℤ) := fun u : IncTuple m => if lwWeight u = w then a u else 0
  have hp (w : ℤ) : p w ∈ S := hg a ha w
  have he : lwDiag f a = ∑ w ∈ W, f w • p w := by
    ext u
    have hmem : lwWeight u ∈ W := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [lwDiag, Finset.sum_apply, p, smul_eq_mul, mul_ite, hmem]
  change lwDiag f a ∈ S
  rw [he]
  exact S.sum_mem fun w _ => S.smul_mem _ (hp w)

/-- The rescaled symbol factors through the original symbol, even after quotienting by S. -/
theorem cRank_weight_orbit_le {k : ℕ} (S : Submodule ℂ (CF (k+1))) (hg : Graded S)
    (z : Fin 28 → ℂ) (d t : ℂ) (ht : t ≠ 0) (w : ℤ) :
    cRank S (fun j => d * t ^ (wt j - w) * z j) ≤ cRank S z := by
  classical
  let A : CF k →ₗ[ℂ] CF k := lwDiag (fun n => t ^ (-n))
  let B : CF (k+1) →ₗ[ℂ] CF (k+1) := lwDiag (fun n => d * t ^ (n-w))
  let Q := S.mapQ S B (lwDiag_mem S hg _)
  let L := S.mkQ.comp (cwedge z)
  have he : S.mkQ.comp (cwedge (fun j => d * t ^ (wt j - w) * z j)) = (Q.comp L).comp A := by
    apply LinearMap.ext
    intro a
    change S.mkQ _ = S.mkQ (B (cwedge z (A a)))
    congr 1
    ext u
    simp only [cwedge, LinearMap.coe_mk, AddHom.coe_mk, A, B, lwDiag, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let v : IncTuple k := ⟨u.val ∘ j.succAbove, u.property.comp (Fin.strictMono_succAbove j)⟩
    have hew : lwWeight u = wt (u.val j) + lwWeight v := Fin.sum_univ_succAbove (fun l => wt (u.val l)) j
    have hepow : t ^ (lwWeight u - w) * t ^ (-lwWeight v) = t ^ (wt (u.val j) - w) := by
      rw [← zpow_add₀ ht]; congr 1; omega
    rw [← hepow]
    change _ = d * t ^ (lwWeight u - w) * ((-1 : ℂ) ^ (j : ℕ) * z (u.val j) * (t ^ (-lwWeight v) * a v))
    ring
  unfold cRank
  rw [he]
  apply (Submodule.finrank_mono (LinearMap.range_comp_le_range A (Q.comp L))).trans
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le Q L.range

private def lwWedgeRight {k : ℕ} (a : CF k) : (Fin 28 → ℂ) →ₗ[ℂ] CF (k+1) where
  toFun z := cwedge z a
  map_add' x y := by ext u; simp [cwedge, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c z := by ext u; simp [cwedge, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- A basis of the image at z stays independent under small perturbations of the symbol. -/
theorem cRank_eventually_ge {k : ℕ} (S : Submodule ℂ (CF (k+1))) (z : Fin 28 → ℂ) :
    ∀ᶠ y in 𝓝 z, cRank S z ≤ cRank S y := by
  classical
  let R (y : Fin 28 → ℂ) := S.mkQ.comp (cwedge (k:=k) y)
  let n := Module.finrank ℂ (R z).range
  let b := Module.finBasis ℂ (R z).range
  have hh (i : Fin n) : ∃ a : CF k, R z a = (b i).val := (b i).property
  choose a ha using hh
  let e := (Module.finBasis ℂ (CF (k+1) ⧸ S)).equivFun
  let F (y : Fin 28 → ℂ) (i : Fin n) := e (R y (a i))
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    exact (e.toLinearMap.comp (S.mkQ.comp (lwWedgeRight (a i)))).continuous_of_finiteDimensional
  have hli : LinearIndependent ℂ (F z) := by
    have hb := (b.linearIndependent.map' (R z).range.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)).map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
    have heq : F z = e.toLinearMap ∘ ((R z).range.subtype ∘ b) := by
      funext i
      exact congrArg e (ha i)
    rw [heq]
    exact hb
  have ho : IsOpen {v : Fin n → (Fin (Module.finrank ℂ (CF (k+1) ⧸ S)) → ℂ) | LinearIndependent ℂ v} := isOpen_setOfPred_linearIndependent
  have he : ∀ᶠ y in 𝓝 z, LinearIndependent ℂ (F y) := hF.continuousAt.preimage_mem_nhds (ho.mem_nhds hli)
  filter_upwards [he] with y hy
  let v (i : Fin n) : (R y).range := ⟨R y (a i), a i, rfl⟩
  have hi : LinearIndependent ℂ v := LinearIndependent.of_comp (e.toLinearMap.comp (R y).range.subtype) hy
  change n ≤ Module.finrank ℂ (R y).range
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

theorem lowest_weight {k r : ℕ} (S : Submodule ℂ (CF (k+1))) (hw : Function.Injective wt)
    (hg : Graded S) (h : ∀ i, r ≤ cRank S (Pi.single i 1)) (z : Fin 28 → ℂ) (hz : z ≠ 0) :
    r ≤ cRank S z := by
  classical
  have hs : {j : Fin 28 | z j ≠ 0}.Nonempty := by
    by_contra h0
    apply hz
    funext j
    by_contra hj
    exact h0 ⟨j, hj⟩
  obtain ⟨i, hi, hmin⟩ := Set.exists_min_image _ wt (Set.toFinite _) hs
  change z i ≠ 0 at hi
  let p (t : ℂ) (j : Fin 28) := (z i)⁻¹ * t ^ (wt j - wt i).toNat * z j
  have hp : Continuous p := by apply continuous_pi; intro j; dsimp [p]; fun_prop
  have hp0 : p 0 = Pi.single i 1 := by
    funext j
    by_cases hji : j = i
    · subst j; simp [p, hi]
    · rw [Pi.single_eq_of_ne hji]
      by_cases hj : z j = 0
      · simp [p, hj]
      · have hh := hmin j hj
        have hn : (wt j - wt i).toNat ≠ 0 := by
          have hh' : wt j ≠ wt i := fun he => hji (hw he)
          omega
        simp [p, hn]
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), cRank S (p 0) ≤ cRank S (p t) := hp.continuousAt (cRank_eventually_ge S (p 0))
  have hex : ∃ t : ℂ, t ≠ 0 ∧ cRank S (p 0) ≤ cRank S (p t) := by
    have hne : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
    exact (hne.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨t, ht, hrt⟩ := hex
  rw [hp0] at hrt
  apply (h i).trans (hrt.trans _)
  have heq : p t = fun j => (z i)⁻¹ * t ^ (wt j - wt i) * z j := by
    funext j
    by_cases hj : z j = 0
    · simp [p, hj]
    · have hnon := sub_nonneg.mpr (hmin j hj)
      simp only [p, ← zpow_natCast t, Int.toNat_of_nonneg hnon]
  rw [heq]
  exact cRank_weight_orbit_le S hg z _ _ ht _

end
end F4Sp3Sp1InstantonComplex
