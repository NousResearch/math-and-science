import Lemmas.RelQuarticRowsKa
import Lemmas.RelQuarticRowsKb
namespace F4Sp3Sp1InstantonComplex.RelQ
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
relSmall rowsKc 222 224 4
theorem rowsK : Interval 216 224 := joinPart rowsKQuarter (joinPart rowsKa (joinPart rowsKb rowsKc))
end F4Sp3Sp1InstantonComplex.RelQ
