import Lemmas.CubNumFD128
import Lemmas.CubNumFD160
import Lemmas.CubNumFD192
import Lemmas.CubNumFD224
namespace E8E7Sp1InstantonComplex.CubNum
set_option maxRecDepth 8192
set_option maxHeartbeats 0
theorem zf1 : seg false false 128 128 = 3780 := glue (glue f128 f160) (glue f192 f224)
theorem zd1 : seg false true 128 128 = 3778 := glue (glue d128 d160) (glue d192 d224)
end E8E7Sp1InstantonComplex.CubNum
