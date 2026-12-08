import Lemmas.MixedTwo
import Lemmas.ChangeIdeal
import Lemmas.ExtendWedgeSpan
namespace Spin10InstantonComplex
noncomputable section
private theorem mixedIdeal (g : CV ≃ₗ[ℂ] CV) (hg : (extendReal spin10u1Subspace).map (tuplePull g 2).toLinearMap = splitTwo) (k : Fin 4) : (extendReal (realIdeal (k.val+1))).map (tuplePull g (k.val+1)).toLinearMap = splitIdeal (k.val+1) := by
  have h3 : (extendReal W3).map (tuplePull g 3).toLinearMap = splitTail 1 := by
    rw [W3,extendReal_wedgeSpan,tuplePull_step,hg]; rfl
  have h4 : (extendReal W4).map (tuplePull g 4).toLinearMap = splitTail 2 := by
    rw [W4,extendReal_wedgeSpan,tuplePull_step,h3]; rfl
  fin_cases k
  · change (extendReal (⊥ : Submodule ℝ (Form 1))).map _ = ⊥
    have hb : extendReal (⊥ : Submodule ℝ (Form 1)) = ⊥ := by
      apply le_antisymm _ bot_le
      intro z hz; have hr : Rpart z = 0 := hz.1; have hi : Ipart z = 0 := hz.2
      show z = 0; rw [← lift_parts z,hr,hi]; rfl
    rw [hb,Submodule.map_bot]
  · exact hg
  · exact h3
  · exact h4
private theorem mixedGrow (g : CV ≃ₗ[ℂ] CV) (hg : (extendReal spin10u1Subspace).map (tuplePull g 2).toLinearMap = splitTwo) (k : Fin 4) (x : V) : realGrow k.val x = splitGrow k.val (covPull g (complexX x)) := by
  rw [realGrow_complex]; unfold unsplitGrow splitGrow splitAug
  let e := tuplePull g (k.val+1)
  rw [← e.finrank_map_eq (extendReal (realIdeal (k.val+1)) ⊔ (cwedge k.val (complexX x)).range), ← e.finrank_map_eq (extendReal (realIdeal (k.val+1))), Submodule.map_sup, mixedIdeal g hg k,tuplePull_range]
theorem transfer_real_degree (k : Fin 4) (h : ∀ z : CV, z ≠ 0 → symbolTarget k ≤ splitGrow k.val z) (x : V) (hx : x ≠ 0) : symbolTarget k ≤ realGrow k.val x := by
  obtain ⟨g,hg⟩ := mixedTwo_exists
  have hn : covPull g (complexX x) ≠ 0 := by
    intro H; apply hx; ext i
    have B := covPull_inv g.symm (complexX x)
    rw [LinearEquiv.symm_symm,H] at B
    have C := congrFun B i
    simpa [covPull,evalCov,complexX] using C.symm
  rw [mixedGrow g hg]; exact h _ hn
theorem transfer_real (h : ∀ (k : Fin 4) (z : CV), z ≠ 0 → symbolTarget k ≤ splitGrow k.val z) (x : V) (hx : x ≠ 0) : RankAt x := by
  have R (k : Fin 4) := transfer_real_degree k (h k) x hx
  exact (rankAt_iff_realGrow x).mpr ⟨R 0,R 1,R 2,R 3⟩
end
end Spin10InstantonComplex
