import Lemmas.RelQuarticRowsL224
import Lemmas.RelQuarticRowsL226
import Lemmas.RelQuarticRowsL228
namespace F4Sp3Sp1InstantonComplex.RelQ
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
relSmall rowsL230 230 232 1
theorem rowsL : Interval 224 232 := joinPart rowsL224 (joinPart rowsL226 (joinPart rowsL228 rowsL230))
end F4Sp3Sp1InstantonComplex.RelQ
