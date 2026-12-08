import Lemmas.CubicFC0
import Lemmas.CubicFC123
import Lemmas.CubicFC45
import Lemmas.CubicFC67
import Lemmas.CubicRankBase
namespace E7Su8InstantonComplex
open CubicCert
theorem cubic_full : Module.finrank ℂ C3a = 4340 := (finish false full0 full1 full2 full3 full4 full5 full6 full7).trans (by decide)
end E7Su8InstantonComplex
