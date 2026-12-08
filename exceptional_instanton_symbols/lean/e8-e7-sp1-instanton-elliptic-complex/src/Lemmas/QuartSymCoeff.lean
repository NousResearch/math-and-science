import Lemmas.AxisLin
import Mathlib.Data.Fin.Tuple.Sort
namespace E8E7Sp1InstantonComplex.QuartSym
noncomputable section
def moved {k} (q : Fin 9) (t : IncTuple k) : IncTuple k := let f := axMove q ∘ t.val; ⟨f ∘ Tuple.sort f,(Tuple.monotone_sort f).strictMono_of_injective (((axMoveInv q).injective.comp t.2.injective).comp (Tuple.sort f).injective)⟩
theorem coeff_move {k} (q : Fin 9) (a : CF k) (t : IncTuple k) : AxisPull (axLin q) k a t = (∏ j, (axSign q (t.val j) : ℂ)) • (Equiv.Perm.sign (Tuple.sort (axMove q ∘ t.val)).symm • a (moved q t)) := by
  rw [AxisPullApply]; simp_rw [axLinCb]; rw [AlternatingMap.map_smul_univ]; congr 1
  have h := (AxisCfAlt k a).map_perm (AxisCb ∘ (moved q t).val) (Tuple.sort (axMove q ∘ t.val)).symm
  rw [AxisCfApply] at h; convert h using 2; funext j; simp [moved,Function.comp_def]
theorem filter_move {k} (q : Fin 9) (P Q : IncTuple k → Prop) (h : ∀ t, P (moved q t) ↔ Q t) : (AxisPull (axLin q) k).toLinearMap.comp (rowFilter P) = (rowFilter Q).comp (AxisPull (axLin q) k).toLinearMap := by
  classical
  apply LinearMap.ext; intro a; funext t
  change AxisPull (axLin q) k (rowFilter P a) t = if Q t then AxisPull (axLin q) k a t else 0
  rw [coeff_move]; by_cases H : Q t
  · rw [if_pos H,coeff_move]; congr 2; exact if_pos ((h t).mpr H)
  · rw [if_neg H]; have hz : rowFilter P a (moved q t) = 0 := if_neg (mt (h t).mp H); rw [hz,smul_zero,smul_zero]
end
end E8E7Sp1InstantonComplex.QuartSym
