import Lemmas.QuartNumCertified
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Next195
open Chunks
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def qi : List (G × Nat × Nat) := eval% MP.aids false 13761490858248
def R := qi.map fun (g,a,b) => MP.ar4 false g a b
lemma src : MP.rows false 13761490858248 = R := by unfold MP.rows R; rw [show MP.aids false 13761490858248 = qi by decide +kernel]
quart_step z40 via h40 from [], (start R) rows R fuel 256 skip 0 count 40
quart_step z80 via h80 from z40, h40 rows R fuel 256 skip 40 count 40
quart_step z120 via h120 from z80, h80 rows R fuel 256 skip 80 count 40
quart_step z150 via h150 from z120, h120 rows R fuel 256 skip 120 count 30
quart_step z180 via h180 from z150, h150 rows R fuel 256 skip 150 count 30
quart_step z192 via h192 from z180, h180 rows R fuel 256 skip 180 count 12
quart_step z204 via h204 from z192, h192 rows R fuel 256 skip 192 count 12
private theorem len : R.length ≤ 204 := by decide +kernel
private theorem good : Sparse.good (table (unSnap z204)) = true := by decide +kernel
private theorem size : (table (unSnap z204)).size = 195 := by decide +kernel
theorem fullRank : Module.finrank ℂ (Sparse.space (quartBlock false 13761490858248)) = 195 := by
  rw [blockEq,MP.same,src]; exact @conclude R 204 195 z204 h204 len good size
end E8E7Sp1InstantonComplex.Replay.QuartNum.Next195
