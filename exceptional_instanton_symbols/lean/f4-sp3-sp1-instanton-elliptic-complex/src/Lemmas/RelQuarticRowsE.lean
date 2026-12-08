import Lemmas.RelQuarticRowsD
namespace F4Sp3Sp1InstantonComplex.RelQ
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
relParts rowsE0 96 108
relParts rowsE1 108 120
theorem rowsE : Interval 96 120 := joinPart rowsE0 rowsE1
end F4Sp3Sp1InstantonComplex.RelQ
