import Lemmas.Split
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace E6Sp4InstantonComplex
open Filter Topology
noncomputable section
private def tot (w : Fin 42 → ℤ) {m : ℕ} (u : IncTuple m) : ℤ := ∑ j, w (u.val j)
private def diag (w : Fin 42 → ℤ) {m : ℕ} (f : ℤ → ℂ) : CF m →ₗ[ℂ] CF m where
  toFun a u := f (tot w u) * a u
  map_add' a b := by ext u; simp [mul_add]
  map_smul' c a := by ext u; simp [mul_left_comm]
private theorem diag_mem (w : Fin 42 → ℤ) {m : ℕ} (S : Submodule ℂ (CF m)) (hg : ∀ a ∈ S, ∀ n : ℤ, (fun t : IncTuple m => if (∑ j, w (t.val j))=n then a t else 0) ∈ S) (f : ℤ → ℂ) : S ≤ S.comap (diag w f) := by
  classical
  intro a ha
  let W := Finset.univ.image (@tot w m)
  let p (n : ℤ) := fun u : IncTuple m => if tot w u = n then a u else 0
  have hp (n : ℤ) : p n ∈ S := hg a ha n
  have he : diag w f a = ∑ n ∈ W, f n • p n := by
    ext u
    have hmem : tot w u ∈ W := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [diag, Finset.sum_apply, p, smul_eq_mul, mul_ite, hmem]
  change diag w f a ∈ S
  rw [he]
  exact S.sum_mem fun n _ => S.smul_mem _ (hp n)
private theorem weighted_le {k : ℕ} (w : Fin 42 → ℤ) (S : Submodule ℂ (CF (k+1))) (hg : ∀ a ∈ S, ∀ n : ℤ, (fun t : IncTuple (k+1) => if (∑ j, w (t.val j))=n then a t else 0) ∈ S) (z : CV) (d t : ℂ) (ht : t ≠ 0) : cRank S (fun j => d * t ^ w j * z j) ≤ cRank S z := by
  classical
  let A : CF k →ₗ[ℂ] CF k := diag w (fun n => t ^ (-n))
  let B : CF (k+1) →ₗ[ℂ] CF (k+1) := diag w (fun n => d * t ^ n)
  let Q := S.mapQ S B (diag_mem w S hg _)
  let L := S.mkQ.comp (cwedge z)
  have he : S.mkQ.comp (cwedge (fun j => d * t ^ w j * z j)) = (Q.comp L).comp A := by
    apply LinearMap.ext
    intro a
    change S.mkQ _ = S.mkQ (B (cwedge z (A a)))
    congr 1
    ext u
    simp only [cwedge, LinearMap.coe_mk, AddHom.coe_mk, A, B, diag, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    let v : IncTuple k := ⟨u.val ∘ j.succAbove, u.property.comp (Fin.strictMono_succAbove j)⟩
    have hew : tot w u = w (u.val j) + tot w v := Fin.sum_univ_succAbove (fun l => w (u.val l)) j
    have hepow : t ^ (tot w u) * t ^ (-tot w v) = t ^ w (u.val j) := by rw [← zpow_add₀ ht]; congr 1; omega
    rw [← hepow]
    change _ = d * t ^ (tot w u) * ((-1 : ℂ) ^ (j : ℕ) * z (u.val j) * (t ^ (-tot w v) * a v))
    ring
  unfold cRank
  rw [he]
  apply (Submodule.finrank_mono (LinearMap.range_comp_le_range A (Q.comp L))).trans
  rw [LinearMap.range_comp]
  exact Submodule.finrank_map_le Q L.range
private def wedgeRight {k : ℕ} (a : CF k) : CV →ₗ[ℂ] CF (k+1) where
  toFun z := cwedge z a
  map_add' x y := by ext u; simp [cwedge, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c z := by ext u; simp [cwedge, Finset.mul_sum, mul_assoc, mul_left_comm]
private theorem eventually_ge {k : ℕ} (S : Submodule ℂ (CF (k+1))) (z : CV) : ∀ᶠ y in 𝓝 z, cRank S z ≤ cRank S y := by
  classical
  let R (y : CV) := S.mkQ.comp (cwedge (k:=k) y)
  let n := Module.finrank ℂ (R z).range
  let b := Module.finBasis ℂ (R z).range
  have hh (i : Fin n) : ∃ a : CF k, R z a = (b i).val := (b i).property
  choose a ha using hh
  let e := (Module.finBasis ℂ (CF (k+1) ⧸ S)).equivFun
  let F (y : CV) (i : Fin n) := e (R y (a i))
  have hF : Continuous F := by
    apply continuous_pi
    intro i
    exact (e.toLinearMap.comp (S.mkQ.comp (wedgeRight (a i)))).continuous_of_finiteDimensional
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
theorem torus_graded_rank {k : ℕ} (w : Fin 42 → ℤ) (hw : w 0 = 0 ∧ ∀ i, i ≠ 0 → 0 < w i) (S : Submodule ℂ (CF (k+1))) (hg : ∀ a ∈ S, ∀ n : ℤ, (fun t : IncTuple (k+1) => if (∑ j, w (t.val j))=n then a t else 0) ∈ S) (y : CV) (hy : y 0 ≠ 0) : cRank S axis ≤ cRank S y := by
  classical
  let p (t : ℂ) (j : Fin 42) := (y 0)⁻¹ * t ^ (w j).toNat * y j
  have hp : Continuous p := by apply continuous_pi; intro j; dsimp [p]; fun_prop
  have hp0 : p 0 = axis := by
    funext j
    by_cases hj : j = 0
    · subst j; simp [p, axis, hw.1, hy]
    · have hpos := hw.2 j hj
      have hn : (w j).toNat ≠ 0 := by omega
      simp [p,axis,Pi.single_eq_of_ne hj, hn]
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), cRank S (p 0) ≤ cRank S (p t) := hp.continuousAt (eventually_ge S (p 0))
  have hne : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  obtain ⟨t,ht,hr⟩ := (hne.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  rw [hp0] at hr
  apply hr.trans
  have heq : p t = fun j => (y 0)⁻¹ * t ^ w j * y j := by
    funext j
    have hnn : 0 ≤ w j := by
      by_cases h : j=0
      · simpa only [h,hw.1] using (le_refl (0:ℤ))
      · exact le_of_lt (hw.2 j h)
    simp only [p, ← zpow_natCast t, Int.toNat_of_nonneg hnn]
  rw [heq]
  exact weighted_le w S hg y _ _ ht
end
end E6Sp4InstantonComplex
