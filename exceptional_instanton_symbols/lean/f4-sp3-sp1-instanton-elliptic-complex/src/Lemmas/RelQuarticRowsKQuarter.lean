import Lemmas.RelQuarticRowsD
namespace F4Sp3Sp1InstantonComplex.RelQ
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
def RawOK (a b : Nat) := ∀ n : Nat, a ≤ n → n < b → fastR n = true
theorem rawOKofChunk (a b : Nat) (h : (List.range' a (b-a)).all fastR = true) : RawOK a b := by
  intro n ha hb; apply List.all_eq_true.mp h; simp only [List.mem_range'_1]; omega
theorem rawOKjoin {a b c : Nat} (h : RawOK a b) (k : RawOK b c) : RawOK a c := by
  intro n hl hr; by_cases e : n < b; exact h n hl e; exact k n (by omega) hr
theorem intervalOfRaw {a b : Nat} (h : RawOK (a*32) (b*32)) : Interval a b := by
  intro n hl hr; apply part_sound; apply List.all_eq_true.mpr
  intro j hj; apply Bool.or_eq_true_iff.mpr; right
  simp only [List.mem_range'_1] at hj; exact h _ (by omega) (by omega)
open Lean Elab Command in
elab "relSmall " id:ident a:num b:num chunk:num : command => do
  let nm := fun (i : Nat) => mkIdent (id.getId.appendAfter ("_"++toString i))
  let num := fun (i : Nat) => Syntax.mkNumLit (toString i)
  let mut i := a.getNat * 32
  let stop := b.getNat * 32
  let mut out : Option Ident := none
  let mut count := 0
  let st := num i
  for _ in [:stop-i] do
    if i >= stop then break
    let j := min (i + chunk.getNat) stop
    let p := nm count; count := count+1
    let lo := num i; let hi := num j
    elabCommand (← `(theorem $p : RawOK $lo $hi := rawOKofChunk _ _ (by decide +kernel)))
    if let some prev := out then
      let z := nm count; count := count+1
      elabCommand (← `(theorem $z : RawOK $st $hi := rawOKjoin $prev $p)); out := some z
    else out := some p
    i := j
  let some q := out | throwError "empty interval"
  elabCommand (← `(theorem $id : Interval $a $b := intervalOfRaw $q))
relSmall rowsKQuarter 216 218 4
end F4Sp3Sp1InstantonComplex.RelQ
