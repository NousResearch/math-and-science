import Lemmas.Q4G5Rows42
import Lemmas.Q4SparseChunker
namespace E6Sp4InstantonComplex.Q4Replay.Lane.B42
open ThreeEC Q4Checkpoint
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
private def child {α} (b : Bool) : Tree α → Tree α
  | .leaf => .leaf
  | .node _ _ l r => if b then r else l
private def top {α} [Inhabited α] : Tree α → Nat × α
  | .leaf => default
  | .node k a _ _ => (k,a)
private def srcA := (mkData rs).1
private def aa := eval% child false (child false srcA)
private def ab := eval% child true (child false srcA)
private def ba := eval% child false (child true srcA)
private def bb := eval% child true (child true srcA)
private def lroot := eval% top (child false srcA)
private def rroot := eval% top (child true srcA)
private def rt := eval% top srcA
private def births := eval% (mkData rs).2
def d : Data := (.node rt.1 rt.2 (.node lroot.1 lroot.2 aa ab) (.node rroot.1 rroot.2 ba bb),births)
def z := rs.zipIdx
def q := Fast.check d
theorem hn : count d rs.length = deletedRanks 42 := by decide +kernel
end E6Sp4InstantonComplex.Q4Replay.Lane.B42
