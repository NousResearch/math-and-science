import Lemmas.TrSparseRaw
namespace E6Sp4InstantonComplex
def trFast (g : Fin 36) (i j : Fin 42) : Bool := if i < j then
  let r := trSparseRaw g i j; let v := trNum g i j
  if trN g i j=0 then r == v else if trN g i j=2 then r == -v else r == 0 && v == 0
  else true
theorem trFast_eq (g i j) : trFast g i j = trCheck g i j := by simp only [trFast,trCheck,trSparseRaw_eq]
end E6Sp4InstantonComplex
