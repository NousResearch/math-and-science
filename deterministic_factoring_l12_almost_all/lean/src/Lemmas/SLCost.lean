import Lemmas.SLCore
import Lemmas.SLLoop
import Lemmas.SLBinary
import Lemmas.SLUnaryPow
import Lemmas.SLUnaryCopy
import Lemmas.SLUnaryLength
namespace V7.SL
open Block
variable {k : ℕ}
def atom (o : Op) (d x y : Fin k) : Cmd (k+12) := match o with
  | .copy => SLU.setCopy d x | .len => SLU.setLength d x | .pow2 => SLU.setPow d x
  | .add => binCmd .add d x y | .sub => binCmd .sub d x y | .mul => binCmd .mul d x y | .div => binCmd .div d x y | .mod => binCmd .mod d x y
def fee (o : Op) (a x y : ℕ) := 200*((a.size+x.size+y.size+(o.val x y).size)+2)^2
theorem atomRuns (o : Op) (d x y : Fin k) (v : Vec k) : Runs (atom o d x y) (store 12 v) (fee o (v d) (v x) (v y)) (store 12 (Function.update v d (o.val (v x) (v y)))) := by
  cases o <;> first | apply (SLU.copyRuns ..).mono | apply (SLU.lengthRuns ..).mono | apply (SLU.powRuns ..).mono | apply (binRunsQuad ..).mono
  all_goals dsimp only [fee,Op.val];ring_nf;omega
def price : Stmt k → Vec k → ℕ
  | .skip, _ => 1
  | .lit d x, v => 2*(v d).size+x.size+2
  | .set o d x y,v => fee o (v d) (v x) (v y)
  | .seq p q,v => price p v+price q (p.eval v)
  | .cond x p q,v => (if v x=0 then price p v else price q v)+1
  | .rep x p,v => Count.repeatBound (v x) (fun j => price p ((p.eval^[j]) v))
end V7.SL
