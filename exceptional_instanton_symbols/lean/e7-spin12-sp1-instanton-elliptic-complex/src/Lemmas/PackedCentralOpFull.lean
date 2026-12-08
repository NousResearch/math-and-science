import Lemmas.PackedCentralReplay
namespace E7Spin12Sp1InstantonComplex.PackedFour.Cert
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option compiler.extract_closed false
set_option Elab.async false
private def literal : List Code := eval% centralSrc.map (fun x => wire (fast false x))
private def chunkOps (i : ℕ) := ((ops literal).drop (i*32)).take 32
macro "emitOpsFull" : command => do
  let mut cs := #[]; let mut acc ← `(term| ([] : List Witness))
  for ii in [:23] do
    let i := 22-ii; let sym := Lean.mkIdent (Lean.Name.mkSimple ("wit"++toString i)); let n := Lean.quote i
    cs := cs.push (← `(command| private def $sym : List Witness := eval% chunkOps $n)); acc ← `(term| $sym ++ $acc)
  let nm := Lean.mkIdent `ww
  cs := cs.push (← `(command| private def $nm : List Witness := $acc)); return ⟨Lean.mkNullNode cs⟩
emitOpsFull
theorem central_full_replay : ∃ ls, opCheck literal ls = some 627 := by refine ⟨ww,?_⟩; decide +kernel
end E7Spin12Sp1InstantonComplex.PackedFour.Cert
