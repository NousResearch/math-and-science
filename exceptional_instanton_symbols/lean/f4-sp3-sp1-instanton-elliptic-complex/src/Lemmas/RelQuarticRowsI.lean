import Lemmas.RelQuarticRowsD
namespace F4Sp3Sp1InstantonComplex.RelQ
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
relParts rowsI0 192 196
relParts rowsI1 196 200
relParts rowsI2 200 204
theorem rowsI : Interval 192 204 := joinPart rowsI0 (joinPart rowsI1 rowsI2)
end F4Sp3Sp1InstantonComplex.RelQ
