import Lemmas.PackedCentralWire
namespace E7Spin12Sp1InstantonComplex.PackedFour.Cert
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option compiler.extract_closed false
set_option Elab.async false
def wrs (d : Bool) := centralSrc.map (fun x => wire (fast d x))
macro "proveWireInputs" d:term "," name:ident "," lemmaName:ident : command => do
  let mut cs := #[]; let mut ls ← `(term| ([] : List Code)); let mut vs ← `(term| ([] : List QcRaw)); let mut pf ← `(term| (rfl : ([] : List QcRaw).map (fun x => wire (fast $d x)) = []))
  for ii in [:23] do
    let i := 22-ii; let sym := fun (s : String) => Lean.mkIdent (Lean.Name.mkSimple (name.getId.toString ++ s ++ toString i)); let x := sym "X"; let z := sym "Z"; let h := sym "H"; let n := Lean.quote (32*i)
    cs := cs.push (← `(command| private def $x : List QcRaw := eval% (centralSrc.drop $n).take 32))
    cs := cs.push (← `(command| private def $z : List Code := eval% List.map (fun u => wire (fast $d u)) $x))
    cs := cs.push (← `(command| private theorem $h : List.map (fun u => wire (fast $d u)) $x = $z := by decide +kernel))
    pf ← `(term| List.map_append.trans (congrArg₂ List.append $h $pf)); vs ← `(term| $x ++ $vs); ls ← `(term| $z ++ $ls)
  cs := cs.push (← `(command| def $name : List Code := $ls))
  cs := cs.push (← `(command| theorem $lemmaName : wrs $d = $name := by
    have hx : centralSrc = $vs := by decide +kernel
    unfold wrs; rw [hx]; exact $pf))
  return ⟨Lean.mkNullNode cs⟩
lemma wrs_spec (d) : wrs d = (centralSrc.map (fast d)).map (code index) := by simp [wrs,List.map_map,Function.comp_def,wire_eq]
end E7Spin12Sp1InstantonComplex.PackedFour.Cert
