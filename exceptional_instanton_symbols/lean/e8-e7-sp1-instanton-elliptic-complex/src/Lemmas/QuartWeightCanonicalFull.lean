import Lemmas.QuartWeightsData
import Lemmas.QuartSymFast
namespace E8E7Sp1InstantonComplex.QuartWeights
open QuartSym
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def ct (d : Bool) (x : Nat × Nat) := (canonFast d x.1,x.2)
def cF := eval% rawF.map (ct false)
def cD := eval% tableD.map (ct true)
def freqsF := eval% (weighed cF).toList
lemma drop_join {A : Type} (x y : List A) (s n : Nat) (a : ((x.drop s).take n) = ((y.drop s).take n)) (b : x.drop (s+n) = y.drop (s+n)) : x.drop s = y.drop s := by
  have t := congrArg₂ (· ++ ·) a b
  simpa only [←List.drop_drop,List.take_append_drop] using t
open Lean Elab Command
elab "check_canon_slices " raw:ident " vs " tab:ident " using " d:term " from " base:num " to " stop:num " stride " stride:num " via " last:ident " as " thm:ident : command => do
  let mut prev := last
  let step := stride.getNat
  for i in (List.range' base.getNat (stop.getNat-base.getNat)).reverse do
    if (i-base.getNat)%step != 0 then continue
    let n := Syntax.mkNumLit (toString i)
    let k := Syntax.mkNumLit (toString (min step (stop.getNat-i)))
    let nm := if i == base.getNat then thm else mkIdent (Name.mkSimple ("cc_" ++ raw.getId.toString ++ "_" ++ toString i))
    elabCommand (← `(lemma $nm : List.drop $n (List.map (ct $d) $raw) = List.drop $n $tab := drop_join (List.map (ct $d) $raw) $tab $n $k (by rw [←List.map_drop,←List.map_take]; decide +kernel) $prev))
    prev := nm
lemma cFend : (rawF.map (ct false)).drop 94 = cF.drop 94 := by rw [←List.map_drop]; decide +kernel
check_canon_slices rawF vs cF using false from 0 to 94 stride 4 via cFend as fullCert
end E8E7Sp1InstantonComplex.QuartWeights
