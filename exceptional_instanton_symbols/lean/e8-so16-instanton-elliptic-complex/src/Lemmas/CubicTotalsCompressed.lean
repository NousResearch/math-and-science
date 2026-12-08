import Lemmas.CubicOrbitXor
import Lemmas.CubicTotals
namespace E8So16InstantonComplex
theorem c3_totals_compressed (h1 : (blockMatrix 1 false (c3Cases 1).w).rank = 35) (h13 : (blockMatrix 1 false (c3Cases 13).w).rank = 7) (h20 : (blockMatrix 1 false (c3Cases 20).w).rank = 1) (del : ∀ j : Fin 13, (blockMatrix 1 true (c3Cases (j.castLE (by decide))).w).rank = (c3Cases (j.castLE (by decide))).del) : blockTotal 3 false = 15232 ∧ blockTotal 3 true = 15112 := by
  have HB (j : Fin 24) : (blockMatrix 1 false (c3Cases j).w).rank = (c3Cases j).full := by
    rw [c3_full_base]; unfold c3Base; split
    · rename_i h; rw [h]; exact h1
    · split
      · rename_i h; rw [h]; exact h13
      · rename_i h; have T : ∀ j : Fin 24, (c3Cases j).full ≠ 35 → (c3Cases j).full ≠ 7 → (c3Cases j).full = 1 := by decide +kernel
        rw [T j (by assumption) h]; exact h20
  apply cubic_totals_of_reps; intro d j; cases d
  · exact HB j
  · by_cases hj : j.val<13
    · exact del ⟨j.val,hj⟩
    · have H : ∀ j : Fin 24, ¬ j.val<13 → (c3Cases j).w 0 = 3 ∧ (c3Cases j).full=(c3Cases j).del := by decide +kernel
      have hh := H j hj; exact (block_deleted_saturated 1 _ 0 (congrArg Fin.val hh.1)).trans ((HB j).trans hh.2)
end E8So16InstantonComplex
