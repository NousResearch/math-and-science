import Lemmas.Quart668CompressB
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
open Sparse Dep Chunks Radix
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def ca : Array ℤ := eval% (short.map (code 16777216)).toArray
def ma : Array ℤ := eval% (short.map mass).toArray
lemma nummass : short.map mass = ma.toList := by apply beq_iff_eq.mp; decide +kernel
lemma numcodes : short.map (code 16777216) = ca.toList := by apply beq_iff_eq.mp; decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.Cert668B
