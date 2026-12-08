import Lemmas.FourFullFarA
import Lemmas.FourFullFarB1
import Lemmas.FourFullFarB2
namespace F4Sp3Sp1InstantonComplex.FourFull
open DelFour
theorem farTail : DelFour.Witness (C4a.map (erase 0)) 650 1024 579 :=
  joinW farA (joinW farB1 farB2 (by decide) (by decide)) (by decide) (by decide)
end F4Sp3Sp1InstantonComplex.FourFull
