import Lemmas.StreamTree765
namespace E8So16InstantonComplex.Stream
set_option maxHeartbeats 15000000
set_option maxRecDepth 15000
def rightBand (k n : ℕ) := ((tree.items.drop k).take n).all (rightCheck tree access)
theorem right0 : rightBand 0 128 = true := by decide +kernel
end E8So16InstantonComplex.Stream
