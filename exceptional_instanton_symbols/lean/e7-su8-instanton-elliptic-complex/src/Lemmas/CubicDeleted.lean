import Lemmas.CubicDC01
import Lemmas.CubicDC23
import Lemmas.CubicDC45
import Lemmas.CubicDC67
import Lemmas.CubicRankBase
namespace E7Su8InstantonComplex
open CubicCert
theorem cubic_deleted : Module.finrank ℂ (C3a.map (erase 0)) = 4277 := (finish true del0 del1 del2 del3 del4 del5 del6 del7).trans (by decide)
end E7Su8InstantonComplex
