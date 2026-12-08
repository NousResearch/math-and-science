import Lemmas.Q4SparseCheck
namespace E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B2
open ThreeEC Q4Checkpoint
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def xs : List Q4Raw := eval% bucket 2
def rs : List Row := eval% xs.map (q4FastPackedRow true)
def d : Data := eval% treeData (groupData 1)
def z := rs.zipIdx
def q := MG0.check d
theorem hxs : bucket 2 = xs := by decide +kernel
theorem hrs : xs.map (q4FastPackedRow true) = rs := by decide +kernel
theorem hn : count d rs.length = deletedRanks 2 := by decide +kernel
private theorem hA : (z.take 256).all q = true := by decide +kernel
private theorem hB : ((z.drop 256).take 256).all q = true := by decide +kernel
theorem front : (z.take 512).all q = true := by
  have h := List.take_add (i:=256) (j:=256) (l:=z)
  rw [show (512:Nat)=256+256 from rfl,h,List.all_append,hA,hB]; rfl
end E6Sp4InstantonComplex.Q4Replay.Lane.MG0.B2
