import Lemmas.SplitGamma
open Filter Topology
namespace Spin10InstantonComplex

theorem eventually_finrank_range_ge {K E F X : Type*} [NontriviallyNormedField K] [CompleteSpace K] [AddCommGroup E] [Module K E] [NormedAddCommGroup F] [NormedSpace K F] [FiniteDimensional K F] [TopologicalSpace X] (A : X → E →ₗ[K] F) (hA : ∀ v, Continuous (fun x => A x v)) (x : X) : ∀ᶠ y in 𝓝 x, Module.finrank K (A x).range ≤ Module.finrank K (A y).range := by
  classical
  let b := Module.finBasis K (A x).range
  choose v hv using fun i => (b i).property
  have hi : LinearIndependent K (fun i => A x (v i)) := by
    simpa only [hv, Function.comp_def, Submodule.subtype_apply] using b.linearIndependent.map' (A x).range.subtype (Submodule.ker_subtype _)
  have ho := (isOpen_setOfPred_linearIndependent (𝕜 := K) (E := F) (ι := Fin (Module.finrank K (A x).range))).eventually_mem hi
  have hc : Continuous (fun y i => A y (v i)) := continuous_pi fun i => hA (v i)
  filter_upwards [(hc.tendsto x).eventually ho] with y hy
  have hy' : LinearIndependent K (fun i => (A y).rangeRestrict (v i)) := LinearIndependent.of_comp (A y).range.subtype hy
  simpa using hy'.fintype_card_le_finrank

theorem splitGrow_lowerSemicont (k : ℕ) (x : CV) : ∀ᶠ y in 𝓝 x, splitGrow k x ≤ splitGrow k y := by
  classical
  let S := splitIdeal (k+1)
  let A (y : CV) := S.subtype.coprod (cwedge k y)
  have hr (y : CV) : (A y).range = splitAug k y := by simp [A, splitAug, S, LinearMap.range_coprod]
  have hc (v : S × CF k) : Continuous (fun y => A y v) := by
    change Continuous (fun y => (v.1 : CF (k+1)) + cwedge k y v.2)
    apply continuous_const.add
    apply continuous_pi
    intro t
    change Continuous (fun y : CV => ∑ j : Fin (k+1), ((-1:ℂ) ^ (j:ℕ)) * y (t.val j) * v.2 ⟨t.val ∘ j.succAbove, t.property.comp (Fin.strictMono_succAbove j)⟩)
    fun_prop
  filter_upwards [eventually_finrank_range_ge A hc x] with y hy
  rw [hr, hr] at hy
  exact Nat.sub_le_sub_right hy _
end Spin10InstantonComplex
