import Lake.Check.Axioms

open Lake.Check in
def main (args : List String) : IO Unit := do
  let [path, theoremName] := args | throw <| IO.userError "Supply an export and one theorem name"
  let input ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk path .read)
  let allowed := #[``Classical.choice, ``Quot.sound, ``propext]
  IO.ofExcept <| checkAxioms input #[theoremName.toName] #[] allowed
  IO.println s!"Checked the three permitted axioms for {theoremName}."
