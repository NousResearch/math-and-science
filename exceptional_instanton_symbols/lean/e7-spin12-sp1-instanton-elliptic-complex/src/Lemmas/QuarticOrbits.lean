import Lemmas.SplitDefs
namespace E7Spin12Sp1InstantonComplex
noncomputable section
abbrev Weight := Fin 7 → ℤ
def vecWt (i : Fin 64) (u : Fin 7) : ℤ := if u.val=6 then paritySign (i.val%2) else paritySign (sbit (smask i) u.val)
def genWt (g : Fin 69) (u : Fin 7) : ℤ := if g.val < 6 ∨ g.val=66 then 0 else if g.val < 66 then
  let a := g.val-6; let p := pairs15.getD (a/4) (0,1)
  if u.val=p.1 then -2*paritySign (a%4/2) else if u.val=p.2 then -2*paritySign (a%2) else 0
  else if u.val=6 then -2*paritySign (g.val-67) else 0
abbrev QIx := IncTuple 2 × Fin 69
def srcWt (p : QIx) : Weight := vecWt (p.1.val 0) + vecWt (p.1.val 1) + genWt p.2
def qCol (d : Bool) (p : QIx) : CF 4 := let v := cwedge (Pi.single (p.1.val 0) 1) (cwedge (Pi.single (p.1.val 1) 1) (splitForm p.2)); if d then erase 0 v else v
def qBlock (d : Bool) (w : Weight) := Submodule.span ℂ (qCol d '' {p | srcWt p = w})
def qKey (d : Bool) (w : Weight) : List ℤ :=
  let xs := (List.finRange 6).map (fun i => w (Fin.castSucc i)); let z := w 6
  if d then xs.mergeSort ++ [z] else
    let a := (xs.map Int.natAbs).mergeSort.map Int.ofNat
    let sign := paritySign ((xs.filter (· < 0)).length)
    [sign * a.headD 0] ++ a.drop 1 ++ [|z|]
def ws := Finset.univ.image srcWt
def repWt (_d : Bool) (key : List ℤ) : Weight := fun j => key.getD j.val 0
def orbitTotal (d : Bool) : ℕ := ∑ key ∈ ws.image (qKey d), (ws.filter (fun w => qKey d w = key)).card * Module.finrank ℂ (qBlock d (repWt d key))
def qSpace (d : Bool) : Submodule ℂ (CF 4) := if d then C4a.map (erase 0) else C4a
-- The rank theorem is proved in Lemmas.QuarticOrbitFactorization, downstream of these definitions.
end
end E7Spin12Sp1InstantonComplex
