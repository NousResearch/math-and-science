import Lemmas.QuartNum195A
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q100
open Chunks
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def qi : List (G × Nat × Nat) := eval% MP.aids false 11212362824142
def R := qi.map fun (g,a,b) => MP.ar4 false g a b
lemma src : MP.rows false 11212362824142 = R := by unfold MP.rows R; rw [show MP.aids false 11212362824142 = qi by decide +kernel]
quart_step z40 via h40 from [], (start R) rows R fuel 160 skip 0 count 40
quart_step z64 via h64 from z40, h40 rows R fuel 160 skip 40 count 24
quart_step z80 via h80 from z64, h64 rows R fuel 160 skip 64 count 16
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q100
