import Lemmas.StreamTree765
namespace E8So16InstantonComplex.Stream
set_option maxHeartbeats 15000000
set_option maxRecDepth 15000
def leftBand (k n : ℕ) := (((List.finRange 816).drop k).take n).all (leftCheck tree access)
theorem left0 : leftBand 0 64 = true := by decide +kernel
end E8So16InstantonComplex.Stream
