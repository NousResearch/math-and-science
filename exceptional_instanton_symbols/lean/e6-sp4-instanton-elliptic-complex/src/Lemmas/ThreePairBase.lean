import Lemmas.ThreeRow
namespace E6Sp4InstantonComplex.ThreeRow
abbrev PairEntry := (U × U) × ℤ
def atom (p : IncTuple 2 × ℤ) : PairEntry := ((p.1.val 0,p.1.val 1),p.2)
set_option maxRecDepth 8192
set_option maxHeartbeats 18000000
def pairTable : List (List PairEntry) := eval% List.ofFn fun (g : G) => (row2 g).map atom
def pairs (g : G) := pairTable.getD g.val []
theorem pairZero : pairs 0 = (row2 0).map atom := by decide +kernel
end E6Sp4InstantonComplex.ThreeRow
