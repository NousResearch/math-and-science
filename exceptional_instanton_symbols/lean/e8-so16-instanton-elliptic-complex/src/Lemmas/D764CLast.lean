import Lemmas.D764Tree
namespace E8So16InstantonComplex.D764
open QuarticSparse
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
theorem c10 : (band 100).all quick := by decide +kernel
theorem c11 : (band 110).all quick := by decide +kernel
end E8So16InstantonComplex.D764
