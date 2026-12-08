import Lemmas.RelQuarticPart
namespace F4Sp3Sp1InstantonComplex.RelQ
def Interval (a b : ℕ) := ∀ n : ℕ, a ≤ n → n < b → rPart n = true
theorem singletonPart (a : ℕ) (h : fPart a = true) : Interval a (a+1) := by
  intro n hl hr
  have e : n=a := by omega
  subst n
  exact part_sound _ h
theorem joinPart {a b c : ℕ} (u : Interval a b) (v : Interval b c) : Interval a c := by intro n hl hr; by_cases h : n<b; exact u _ hl h; exact v _ (by omega) hr
open Lean Elab Command in
elab "relParts " id:ident a:num b:num : command => do
  let nm := fun (i j : Nat) => mkIdent (id.getId.appendAfter ("_"++toString i++"_"++toString j))
  let num := fun (i : Nat) => Syntax.mkNumLit (toString i)
  let mut st : Array (Nat × Nat × Ident) := #[]
  for i in [a.getNat:b.getNat] do
    let n := nm i (i+1); let i' := num i; let j' := num (i+1)
    elabCommand (← `(theorem $n : Interval $i' $j' := singletonPart _ (by decide +kernel)))
    st := st.push (i,i+1,n)
  while st.size > 1 do
    let mut nx := #[]
    for i in [:((st.size+1)/2)] do
      let (x,y,l) := st[2*i]!
      if h : 2*i+1 < st.size then
        let (_,z,r) := st[2*i+1]; let n := nm x z; let xx := num x; let zz := num z
        elabCommand (← `(theorem $n : Interval $xx $zz := joinPart $l $r)); nx := nx.push (x,z,n)
      else nx := nx.push (x,y,l)
    st := nx
  let (_,_,r) := st[0]!; elabCommand (← `(theorem $id : Interval $a $b := $r))
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
relParts rowsD 72 96
end F4Sp3Sp1InstantonComplex.RelQ
