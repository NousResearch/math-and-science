import Lemmas.CubNumEa
import Lemmas.CubNumE16
import Lemmas.CubNumE32
import Lemmas.CubNumE64
import Lemmas.CubNumE96
import Lemmas.CubNumE128
import Lemmas.CubNumE160
import Lemmas.CubNumE192
import Lemmas.CubNumE224
import Lemmas.CubNumE256
import Lemmas.CubNumE288
import Lemmas.CubNumE320
import Lemmas.CubNumE352
import Lemmas.CubNumE384
import Lemmas.CubNumE416
import Lemmas.CubNumE448
import Lemmas.CubNumE480
namespace E8E7Sp1InstantonComplex.CubNum
set_option maxRecDepth 8192
set_option maxHeartbeats 0
private theorem q0 : seg true false 0 128 = 3724 := glue (glue (glue ePartA e16) e32) (glue e64 e96)
private theorem q1 : seg true false 128 128 = 3724 := glue (glue e128 e160) (glue e192 e224)
private theorem q2 : seg true false 256 128 = 3724 := glue (glue e256 e288) (glue e320 e352)
private theorem q3 : seg true false 384 128 = 3724 := glue (glue e384 e416) (glue e448 e480)
theorem e7 : idealDim true 3 false = 14896 := of_seg (glue (glue q0 q1) (glue q2 q3))
end E8E7Sp1InstantonComplex.CubNum
