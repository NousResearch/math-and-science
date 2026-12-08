import Lemmas.Q4FullRemaining24
import Lemmas.Q4DeletedG2Rank
namespace E6Sp4InstantonComplex.Q4Replay
open ThreeEC Lane.Fast
set_option Elab.async false
def cachedInputs (k : ℕ) := Q4Fine.bucket (Fin.ofNat 512 k)
attribute [local irreducible] rankFast ThreeEC.rank? q4FastPackedRow Q4Fine.bucket
theorem kernel_bucket (k n : ℕ) (xs : List Q4Raw) (rs : List Row) (hx : cachedInputs k = xs) (hr : xs.map (q4FastPackedRow false) = rs) (hn : rankFast 1024 rs = some n) : q4FastFineScore false k = n := by
  change (ThreeEC.rank? 1024 ((cachedInputs k).map (q4FastPackedRow false))).getD 100000 = n
  rw [hx,hr,←rank_eq, hn]
  rfl
end E6Sp4InstantonComplex.Q4Replay
