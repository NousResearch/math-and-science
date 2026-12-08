import Lemmas.QuartWeightsNormalize
namespace E8E7Sp1InstantonComplex.QuartWeights
open Replay
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def codesQ := eval% cellCodes
lemma codesQ_eq : cellCodes = codesQ := by decide +kernel
def comboQ (p g : Nat) := (orders 8 (lows g)).all (fun v => let t := dig p 8 + dig g 8; let u := so ((lows p).zipWith (·+·) v); codesQ.contains (lc (u++[t])))
def gp (p : Nat) := genReps.all (comboQ p)
def comboPart (s n : Nat) := ((pairReps.drop s).take n).all gp
def inputPair (a b : Nat) := if a < b then validInput (wt a + wt b) pairReps else true
def inputRow (a : Nat) := (List.range 112).all (inputPair a)
def inputBand (a n : Nat) := (List.range' a n).all inputRow
lemma band_append (a n m : Nat) (h : inputBand a n = true) (k : inputBand (a+n) m = true) : inputBand a (n+m) = true := by
  have t := @List.range'_append a n m 1
  simp only [one_mul] at t
  simpa only [inputBand,←t,List.all_append,Bool.and_eq_true] using And.intro h k
theorem weight_generators (g : G) : chartOK genReps (gw g) := input_ok _ _ (Or.inl rfl) ((by decide +kernel : ∀ i : G, validInput (gw i) genReps = true) g)
end E8E7Sp1InstantonComplex.QuartWeights
