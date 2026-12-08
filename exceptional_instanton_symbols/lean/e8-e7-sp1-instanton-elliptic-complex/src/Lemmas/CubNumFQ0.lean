import Lemmas.CubNumFD0
import Lemmas.CubNumFD32
import Lemmas.CubNumFD64
import Lemmas.CubNumFD96
namespace E8E7Sp1InstantonComplex.CubNum
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem zf0 : seg false false 0 128 = 3780 := glue (glue f0 f32) (glue f64 f96)
theorem zd0 : seg false true 0 128 = 3780 := glue (glue d0 d32) (glue d64 d96)
end E8E7Sp1InstantonComplex.CubNum
