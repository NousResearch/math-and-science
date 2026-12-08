import Lemmas.D764Tree
namespace E8So16InstantonComplex.D764
open QuarticSparse
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 30000
theorem c4 : (band 40).all quick := by decide +kernel
theorem c5 : (band 50).all quick := by decide +kernel
theorem c6 : (band 60).all quick := by decide +kernel
theorem c7 : (band 70).all quick := by decide +kernel
end E8So16InstantonComplex.D764
