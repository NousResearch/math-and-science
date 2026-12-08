import Lemmas.Q4DeletedLane
import Lemmas.Q4CheckpointDeleted0
import Lemmas.Q4SparseMix
namespace E6Sp4InstantonComplex.Q4Replay.Lane.MG0
open Q4Checkpoint ThreeEC Q4Merge
set_option maxHeartbeats 80000000
set_option maxRecDepth 100000
set_option Elab.async false
def treeData (d : Payload) : Data := Id.run do
  let mut vs : Array (Nat × Act) := #[]
  let mut ks : Std.TreeMap Nat Nat := ∅
  for i in [:d.1.size] do
    let a := packedAct d i
    if let some (k,_) := a then ks := ks.insert k (packedBirth d k)
    vs := vs.push (i,a)
  return (mkT vs 0 vs.size,mkT ks.toArray 0 ks.size)
def act (read : Nat → Option Row) : Nat → Row → Option Act
  | 0,_ => none
  | _+1,[] => some none
  | f+1,(k,v)::rs => match read k with
    | none => some (some (k,(k,v)::rs))
    | some q => let u := q.head!.2; let g : Int := Int.gcd u v; let c := u/g
                if c=0 then none else act read f (mixSafe (-(v/g)) q c ((k,v)::rs))
private theorem act_eq (read : Nat → Option Row) (f : Nat) (r : Row) : act read f r = action read f r := by
  induction f generalizing r with
  | zero => rfl
  | succ f ih =>
    cases r with
    | nil => rfl
    | cons p rs =>
      obtain ⟨k,v⟩ := p
      cases e : read k with
      | none => simp [act,action,e]
      | some q => simp only [act,action,e,mix_correct,ih]
def check (d : Data) (p : Row × Nat) :=
  let birth := fun k => lookupT 0 k d.2
  let A := fun i => lookupT none i d.1
  (act (view birth A p.2) 1024 (addS 1 p.1 []) == some (A p.2)) && valid birth p.2 (A p.2)
theorem check_eq (d : Data) : check d = chk d := by
  funext p; simp only [check,act_eq]; rfl
end E6Sp4InstantonComplex.Q4Replay.Lane.MG0
