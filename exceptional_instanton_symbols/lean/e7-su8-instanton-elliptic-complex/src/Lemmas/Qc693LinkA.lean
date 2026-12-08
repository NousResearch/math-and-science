import Lemmas.Qc693Replay
namespace E7Su8InstantonComplex.QcPacked.R693
open LowRankCert LowRankCert.Packed
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option Elab.async false
inductive LUT where | leaf | tree (k v : ℕ) (l r : LUT) deriving Lean.ToExpr, Inhabited
def lutGet : LUT → ℕ → ℕ
| .leaf,_ => 0
| .tree k v l r,i => if i < k then lutGet l i else if k < i then lutGet r i else v
def makeLut : ℕ → List (ℕ × ℕ) → LUT
| 0,_ => .leaf
| _+1,[] => .leaf
| f+1,x::xs => let rs := x::xs; let m:=rs.length/2; let p:=rs[m]!; .tree p.1 p.2 (makeLut f (rs.take m)) (makeLut f (rs.drop (m+1)))
def upTree : LUT := eval% makeLut 20 (ids.toList.zipIdx.map Prod.swap)
def downTree : LUT := eval% makeLut 20 ids.toList.zipIdx
def up (r : Row) := r.map fun p => (lutGet upTree p.1,p.2)
def invOK (r : Row) := r.all fun p => lutGet downTree (lutGet upTree p.1) == p.1
macro "qc_input_shard " p:ident b:ident s:ident x:ident y:ident z:ident : command => `(section
  def $s : List Row := eval% List.map rekey $p
  theorem $x : List.map up $s = $p := by decide +kernel
  theorem $y : List.map tag $s = List.map Prod.fst $b := by decide +kernel
  theorem $z : List.all $s invOK = true := by decide +kernel
  end)
qc_input_shard p0 b0 sh0 x0 y0 z0
qc_input_shard p1 b1 sh1 x1 y1 z1
qc_input_shard p2 b2 sh2 x2 y2 z2
end E7Su8InstantonComplex.QcPacked.R693
