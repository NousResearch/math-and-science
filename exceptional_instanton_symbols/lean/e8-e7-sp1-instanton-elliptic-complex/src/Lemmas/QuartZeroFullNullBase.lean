import Lemmas.QuartZeroFullCompact
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Pack
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def fastAcc : Row → Std.TreeMap Nat ℤ
| [] => ∅
| (i,v)::xs => Dep.accRow v (canon i) (fastAcc xs)
lemma fast_eq (r : Row) (hb : ∀ p∈r, p.1<2016) : fastAcc r = Dep.acc RR r := by
  have he (i : Nat) (hi : i<2016) : Dep.item RR i = canon i := by simp [Dep.item,RR,II,canon,List.getElem?_map,List.getElem?_range hi]
  induction r with
  | nil => rfl
  | cons p r ih => simp only [fastAcc,Dep.acc,he _ (hb p (.head _)),ih (fun q hq => hb q (.tail _ hq))]
def checkN (i : Nat) := (fastAcc (Chunks.unRow 128 sp[i]!)).isEmpty
set_option trace.profiler true in
set_option trace.profiler.threshold 1 in
example : (List.range' 128 2).all checkN = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Pack
