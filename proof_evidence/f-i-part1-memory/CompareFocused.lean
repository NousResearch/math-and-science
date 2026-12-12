import Lake.Check.Axioms
import Lake.Check.Compare

open Lake.Check in
def main (args : List String) : IO Unit := do
  let [originalPath, candidatePath, name] := args
    | throw <| IO.userError "Supply original.ndjson, candidate.ndjson and the theorem name"
  let original ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk originalPath .read)
  let candidate ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk candidatePath .read)
  let target := #[name.toName]
  let legal := #[``Classical.choice, ``Quot.sound, ``propext]
  let primitives := #[
    ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.pow, ``Nat.gcd, ``Nat.div, ``Nat.mod, ``Nat.beq, ``Nat.ble,
    ``Nat.land, ``Nat.lor, ``Nat.xor, ``Nat.shiftLeft, ``Nat.shiftRight, ``String.ofList, ``Char.ofNat,
    ``List, ``eagerReduce, ``Nat, ``String, ``String.mk, ``Char, ``optParam, ``autoParam, ``semiOutParam, ``outParam]
  IO.ofExcept <| compareAt original candidate (target ++ legal) #[] primitives
  IO.ofExcept <| checkAxioms candidate target #[] legal
  IO.println s!"Matched the original type of {name} and verified the candidate's permitted axioms."
