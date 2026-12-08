import Lemmas.QuartWeightsCover
namespace E8E7Sp1InstantonComplex.QuartWeights
open QuartSym Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def dig (n i : Nat) : D := Fin.ofNat 25 (n / 32^i % 32)
def lows (x : Nat) := (List.range 8).map (dig x)
def so (l : List D) := l.insertionSort (· ≥ ·)
def sig (x : Nat) := key (so (lows x) ++ [dig x 8])
def lowCodes : List Nat := [425617404300,354681305550,217246546382,213085796814,79941810638,288178450832,283883483664,150739497488,283749270032,146444534288,283745206800,146310447632,142149698064,354681174482,217242352082,212951579090,79807592914,75646843346,354681170514,217242221138,212947384914,283883483540,150739497364,283749265940,146444530196,283745075732,283745071764,354681170390,217242221014,217242217046]
def mask (h : Nat) := if h=12 then 1073741823 else if h=10 ∨ h=14 then 469626879 else 8295
def cellCodes := [8,10,12,14,16].flatMap fun h => ((List.range 30).filter (Nat.testBit (mask h))).map (fun i => h*32^8 + lowCodes[i]!)
def fullCell (x : Nat) : Cell := ([],lows x,dig x 8)
def splits (v : List D) (t : D) : List Cell := v.dedup.flatMap (fun x => (((v.erase x).dedup.filter (fun y => y ≤ x)).map fun y => ([x,y],(v.erase x).erase y,t)))
def cells (d : Bool) := if d then cellCodes.flatMap (fun x => splits (lows x) (dig x 8)) else cellCodes.map fullCell
def rawTable (d : Bool) := (cells d).map (fun r => (cellRep r,cellWeight r))
def fullRep (x : Nat) := min x (key (((lows x).reverse.map Fin.rev) ++ [dig x 8])) % 32^8 + min (dig x 8).val (24-(dig x 8).val)*32^8
def weighed (l : List (Nat × Nat)) := l.foldr (fun p (m : Std.TreeMap Nat Nat) => m.insert p.1 (p.2 + m.getD p.1 0)) ∅
def table (d : Bool) : List (Nat × Nat) := if d then rawTable true else (weighed ((rawTable false).map (fun p => (fullRep p.1,p.2)))).toList
def tableF := eval% table false
def tableD := eval% table true
def rawF := eval% rawTable false
theorem table_sizes : tableF.length = 43 ∧ tableD.length = 536 ∧ (tableF.map Prod.snd).sum = 47297 ∧ (tableD.map Prod.snd).sum = 47297 := by decide +kernel
end E8E7Sp1InstantonComplex.QuartWeights
