import Lemmas.RelQuarticRowsD
namespace F4Sp3Sp1InstantonComplex.RelQ
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
relParts rowsF0 120 126
relParts rowsF1 126 132
relParts rowsF2 132 138
relParts rowsF3 138 144
theorem rowsF : Interval 120 144 := joinPart (joinPart rowsF0 rowsF1) (joinPart rowsF2 rowsF3)
end F4Sp3Sp1InstantonComplex.RelQ
