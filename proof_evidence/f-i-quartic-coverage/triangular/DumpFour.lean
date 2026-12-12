import Lean.Environment

open Lean

def requireNat (e : Expr) : IO Nat := do
  match e with
  | .lit (.natVal n) => return n
  | _ =>
    if e.getAppFn.isConstOf ``OfNat.ofNat && e.getAppArgs.size == 3 then
      if !e.getAppArgs[0]!.isConstOf ``Nat then
        throw <| IO.userError "Expected Nat at the numeral type"
      let instanceExpr := e.getAppArgs[2]!
      if instanceExpr.getAppFn.constName? != some `instOfNatNat || instanceExpr.getAppArgs != #[e.getAppArgs[1]!] then
        throw <| IO.userError s!"Unexpected literal instance {instanceExpr.getAppFn}"
      match e.getAppArgs[1]! with
      | .lit (.natVal n) => return n
      | _ => pure ()
    throw <| IO.userError s!"Expected literal Nat, got {e.getAppFn} with arity {e.getAppArgs.size}"

partial def writeTree (out : IO.FS.Handle) (e : Expr) (lo hi : Nat) : IO Unit := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  match fn.constName?.map Name.toString, args with
  | some "F4Sp3Sp1InstantonComplex.C3Sparse.LUT.tip", #[x] =>
    let n ← requireNat x
    if n != 0 && hi != lo + 1 then
      throw <| IO.userError s!"Nonzero tip covers a nonsingleton interval {lo} {hi}"
    if n != 0 then out.putStrLn s!"{lo}\t{n}"
  | some "F4Sp3Sp1InstantonComplex.C3Sparse.LUT.fork", #[m, left, right] =>
    let stop ← requireNat m
    if stop <= lo || stop >= hi || stop != (lo + hi) / 2 then
      throw <| IO.userError s!"Bad pivot {stop} in interval {lo} {hi}"
    writeTree out left lo stop
    writeTree out right stop hi
  | _, _ => throw <| IO.userError s!"Unexpected constructor {fn} with arity {args.size}"

def main (args : List String) : IO Unit := do
  let [moduleFile, outputFile] := args | throw <| IO.userError "Supply the intact .olean and output TSV file"
  let (mod, _region) ← readModuleData moduleFile
  let sought := `F4Sp3Sp1InstantonComplex.FourSyz.T
  for name in mod.constNames, ci in mod.constants do
    if name == sought then
      let .defnInfo declaration := ci | throw <| IO.userError "Expected a definition"
      IO.FS.withFile outputFile .write fun out => writeTree out declaration.value 0 9072
      return
  throw <| IO.userError "No FourSyz.T definition in this .olean"
