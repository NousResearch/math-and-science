import Lemmas.QuartTernaryData
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroDeleted
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def cert : Nat × Array Nat := eval% Ternary.build true 13619756937612 4093 1785
def T := Ternary.test true 13619756937612 cert.1 (Ternary.func cert.2 1785 4093)
theorem certificate_size : cert.2.size = 128 := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroDeleted
