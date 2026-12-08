import Lemmas.DelFour0A
import Lemmas.DelFour0B
import Lemmas.DelFour0C
import Lemmas.DelFour0D
import Lemmas.DelFour0E
import Lemmas.DelFour0Core
import Lemmas.FourFullFarTail
namespace F4Sp3Sp1InstantonComplex.DelFour
theorem d0Lower : 7416 ≤ Module.finrank ℂ (C4a.map (erase 0)) := by
  have ab := joinW d0A d0B (by decide) (by decide)
  have cd := joinW d0C d0D (by decide) (by decide)
  have ae := joinW (joinW ab cd (by decide) (by decide)) d0E (by decide) (by decide)
  exact lowerW (joinW (joinW ae d0Core (by decide) (by decide)) FourFull.farTail (by decide) (by decide))
end F4Sp3Sp1InstantonComplex.DelFour
