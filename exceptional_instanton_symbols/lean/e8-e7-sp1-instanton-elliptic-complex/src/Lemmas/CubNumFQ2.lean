import Lemmas.CubNumFD256
import Lemmas.CubNumFD288
import Lemmas.CubNumFD320
import Lemmas.CubNumFD352
namespace E8E7Sp1InstantonComplex.CubNum
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem zf2 : seg false false 256 128 = 3780 := glue (glue f256 f288) (glue f320 f352)
theorem zd2 : seg false true 256 128 = 3710 := glue (glue d256 d288) (glue d320 d352)
end E8E7Sp1InstantonComplex.CubNum
