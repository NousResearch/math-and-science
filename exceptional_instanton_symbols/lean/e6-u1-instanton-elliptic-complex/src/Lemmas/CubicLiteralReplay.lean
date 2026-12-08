import Lemmas.CubicBatch0
import Lemmas.CubicBatch1
import Lemmas.CubicBatch2
import Lemmas.CubicBatch3
import Lemmas.CubicBatch4
import Lemmas.CubicBatch5
namespace E6InstantonComplex.RCSparse
/-- The selected cubic rows admit a sparse left inverse in every generator and axis. -/
theorem literalReplay : ∃ (s : RCColumn → IncTuple 3) (w : RCColumn → Row RCColumn), ∀ i, unitCheck i (bindRow (w i) (fun k => triple pairRow (s k))) = true := by
  apply literalFromBatches
  intro s
  fin_cases s <;> first | exact cb0 | exact cb1 | exact cb2 | exact cb3 | exact cb4 | exact cb5
end E6InstantonComplex.RCSparse
