import Lemmas.RankCompression
namespace E6Su6Sp1InstantonComplex.RankFast
open RankExterior RankBridge
abbrev PairEntry := (U × U) × ℤ
def atom (p : IncTuple 2 × ℤ) : PairEntry := ((p.1.val 0,p.1.val 1),p.2)
def table : List (List PairEntry) := eval% (List.ofFn (fun g : G => (row2 g).map atom))
def pairs (g : G) := table[g.val]!
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem pairs_eq : ∀ g, pairs g = (row2 g).map atom := by decide +kernel
end E6Su6Sp1InstantonComplex.RankFast
