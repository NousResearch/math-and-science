import Lemmas.JordanOfDiagonalization
import Lemmas.DiagonalMaximum
namespace F4InstantonComplex
theorem jordan_identity (X Y : Albert) : jmul (jmul (jmul X X) Y) X = jmul (jmul X X) (jmul Y X) := jordan_of_diagonalization diagonal_maximum X Y
end F4InstantonComplex
