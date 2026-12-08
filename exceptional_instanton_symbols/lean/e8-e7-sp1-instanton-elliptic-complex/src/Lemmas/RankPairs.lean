import Lemmas.SplitModel
namespace E8E7Sp1InstantonComplex.Replay
abbrev U := Fin 112
abbrev G := Fin 136
abbrev PairTerm := Nat × Nat × Int
def pairsSpec (g : G) : List PairTerm := (List.finRange 112).flatMap fun i => (List.finRange 112).filterMap fun j => if i < j then let v := bSign i * splitOp g (flipIx i) j; if v=0 then none else some (i.val,j.val,v) else none
set_option maxRecDepth 8192
set_option maxHeartbeats 0
set_option Elab.async false
def pairTable : Array (List PairTerm) := eval% ((List.finRange 136).map pairsSpec).toArray
def pairs (g : G) := pairTable[g.val]?.getD []
def label (i : Nat) := let p := pairOf (Fin.ofNat 28 i); let a := (1 <<< p.1) ^^^ (1 <<< p.2); (a ^^^ (if a >= 128 then 255 else 0)) + 128*(i/28)
def tag (g : G) := let p := (pairs g).head!; label p.1 ^^^ label p.2.1
theorem tagged : ∀ g : G, (pairs g).all (fun p => label p.1 ^^^ label p.2.1 == tag g) = true := by decide +kernel
end E8E7Sp1InstantonComplex.Replay
