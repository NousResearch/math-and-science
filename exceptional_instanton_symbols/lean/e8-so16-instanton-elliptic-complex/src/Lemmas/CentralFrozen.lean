import Lemmas.CentralBatch
import Lean
open Lean Elab Term
namespace E8So16InstantonComplex.Central
open QuarticSparse Sparse
elab "frozenSeeds%" : term => return toExpr baseRows
def frozen : List (Row Size) := frozenSeeds%
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
lemma freeze_ok : baseRows = frozen := by decide +kernel
lemma c0 : search36 frozen 0 = true := by decide +kernel
end E8So16InstantonComplex.Central
