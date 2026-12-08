import Lemmas.DelFour0CoreA
import Lemmas.DelFour0Mid
import Lemmas.DelFour0CoreB
import Lemmas.DelFour0CoreC
import Lemmas.DelFour0CoreD
import Lemmas.DelFour0CoreE
import Lemmas.DelFour0CoreF
import Lemmas.DelFour0CoreG
import Lemmas.DelFour0CoreH
import Lemmas.DelFour0CoreI
namespace F4Sp3Sp1InstantonComplex.DelFour
theorem d0Core : Witness (C4a.map (erase 0)) 503 650 3411 := by
  have am := joinW d0CoreA cert0Mid (by decide) (by decide)
  have bc := joinW d0CoreB d0CoreC (by decide) (by decide)
  have de := joinW d0CoreD d0CoreE (by decide) (by decide)
  have fg := joinW d0CoreF d0CoreG (by decide) (by decide)
  have hi := joinW d0CoreH d0CoreI (by decide) (by decide)
  have ac := joinW am bc (by decide) (by decide)
  have dg := joinW de fg (by decide) (by decide)
  exact joinW (joinW ac dg (by decide) (by decide)) hi (by decide) (by decide)
end F4Sp3Sp1InstantonComplex.DelFour
