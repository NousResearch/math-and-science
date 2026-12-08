import Lemmas.Q4DeletedLane
import Lean
open Lean Elab Command
namespace E6Sp4InstantonComplex.Q4Replay.G1Chunks
open Lane
theorem joinAt {α : Type} (z : List α) (q : α → Bool) (p n : Nat) (a : ((z.drop p).take n).all q = true) (b : (z.drop (n+p)).all q = true) : (z.drop p).all q = true :=
  splitAll n a (by simpa only [List.drop_drop,Nat.add_comm] using b)
elab "g1_block " z:ident q:ident s:num k:num m:num fin:ident : command => do
  let width := k.getNat
  let num := m.getNat
  let start := s.getNat
  let nm (a : String) (i : Nat) := mkIdent (Name.mkSimple (fin.getId.toString ++ a ++ toString i))
  let pend := quote (start+width*num)
  for i in [:num] do
    let p := quote (start+width*i)
    elabCommand (← `(private theorem $(nm "c" i) : List.all (List.take $k (List.drop $p $z)) $q = true := by decide +kernel))
  elabCommand (← `(private theorem $(nm "a" num) : List.all (List.drop $pend $z) $q = true → List.all (List.drop $pend $z) $q = true := id))
  for j in [:num] do
    let i := num - (j+1)
    let p := quote (start+width*i)
    elabCommand (← `(private theorem $(nm "a" i) : List.all (List.drop $pend $z) $q = true → List.all (List.drop $p $z) $q = true := fun h => joinAt $z $q $p $k $(nm "c" i) ($(nm "a" (i+1)) h)))
  elabCommand (← `(theorem $fin : List.all (List.drop $pend $z) $q = true → List.all (List.drop $s $z) $q = true := $(nm "a" 0)))
section
private def listT := [1,2,3,4,5]
private def predT (i : Nat) := decide (i ≤ 5)
g1_block listT predT 0 2 2 sampleProof
end
end E6Sp4InstantonComplex.Q4Replay.G1Chunks
