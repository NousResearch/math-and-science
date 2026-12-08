import Lemmas.CubNumFD384
import Lemmas.CubNumFD416
import Lemmas.CubNumFD448
import Lemmas.CubNumFD480
namespace E8E7Sp1InstantonComplex.CubNum
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem zf3 : seg false false 384 128 = 3780 := glue (glue f384 f416) (glue f448 f480)
theorem zd3 : seg false true 384 128 = 3716 := glue (glue d384 d416) (glue d448 d480)
end E8E7Sp1InstantonComplex.CubNum
