import Lemmas.QuartWeightCanonicalFull
import Lemmas.QuartDel32Values
import Lemmas.QuartDelHiData
namespace E8E7Sp1InstantonComplex.QuartWeights
open QuartSym Replay.QuartNum
set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
def extrasF : List (Nat × Nat) := [(11562467602696,100),(13761490858248,195),(11491669780810,327),(11558172635528,327),(13690693036362,621),(13757195891080,621),(11420733682060,973),(13619756937612,1820)]
private def candidateSource (d : Bool) := if d then LowDel.through102 ++ LowDel.bigValues else fullVals ++ extrasF
private def dict (d : Bool) := ((candidateSource d).map (fun p => (canonFast d p.1,p.2))).foldl (fun (t : Std.TreeMap Nat Nat) p => t.insert p.1 p.2) ∅
private def propose (d : Bool) := let m := dict d; (if d then cD else freqsF).map (fun p => (p,m.getD p.1 0))
abbrev Record := (Nat × Nat) × Nat
def fullRecords : List Record := eval% propose false
def delRecords : List Record := eval% propose true
def records (d : Bool) := if d then delRecords else fullRecords
def representatives (d : Bool) := (records d).map (fun p => (p.1.1,p.2))
def canonWeights (d : Bool) := if d then cD else freqsF
def target (d : Bool) := if d then 808804 else 823788
def rtotal (l : List Record) := (l.map (fun p => p.1.2*p.2)).sum
lemma candidate_weights (d : Bool) : (records d).map Prod.fst = canonWeights d := by cases d <;> decide +kernel
lemma totals (d : Bool) : rtotal (records d) = target d := by cases d <;> decide +kernel
theorem candidate_shape (d : Bool) : (representatives d).length = (if d then 536 else 43) ∧ ((representatives d).map Prod.fst).Nodup ∧ ((canonWeights d).map Prod.snd).sum = 47297 := by cases d <;> decide +kernel
end E8E7Sp1InstantonComplex.QuartWeights
