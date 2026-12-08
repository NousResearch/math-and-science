import Lemmas.CubicRows
namespace E7Spin12Sp1InstantonComplex.CubicCert
abbrev PairEntry := (U × U) × ℤ
def atom (p : IncTuple 2 × ℤ) : PairEntry := ((p.1.val 0,p.1.val 1),p.2)
def table : List (List PairEntry) := eval% (List.ofFn (fun g : G => (row2 g).map atom))
def pairs (g : G) := table[g.val]!
#eval table.length
end E7Spin12Sp1InstantonComplex.CubicCert
