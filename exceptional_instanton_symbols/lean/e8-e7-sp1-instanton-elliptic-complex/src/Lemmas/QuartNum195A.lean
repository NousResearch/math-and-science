import Lemmas.QuartNumPackedChunks
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Chunks
macro "quart_step " x:ident " via " h:ident " from " a:term ", " ha:term " rows " rs:term " fuel " f:num " skip " k:num " count " m:num : command => `(
  def $x : Pk := eval% snap $f $rs ($k+$m)
  theorem $h : State $rs ($k+$m) $x := @step $f $k $m $rs $a $x $ha (by decide +kernel))
end E8E7Sp1InstantonComplex.Replay.QuartNum.Chunks
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Q195
open Chunks
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def qi : List (G × Nat × Nat) := eval% MP.aids false 13411386079694
def R := qi.map fun (g,a,b) => MP.ar4 false g a b
lemma src : MP.rows false 13411386079694 = R := by unfold MP.rows R; rw [show MP.aids false 13411386079694 = qi by decide +kernel]
quart_step z40 via h40 from [], (start R) rows R fuel 256 skip 0 count 40
quart_step z80 via h80 from z40, h40 rows R fuel 256 skip 40 count 40
end E8E7Sp1InstantonComplex.Replay.QuartNum.Q195
