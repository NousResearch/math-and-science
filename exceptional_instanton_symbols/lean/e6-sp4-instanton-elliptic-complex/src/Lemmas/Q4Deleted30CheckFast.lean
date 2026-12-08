import Lemmas.Q4DeletedLane
import Lemmas.Q4SparseMix
namespace E6Sp4InstantonComplex.Q4Replay.Lane.Fast
open ThreeEC Q4Checkpoint Q4Merge
def act (read : Nat → Option Row) : Nat → Row → Option Act
  | 0,_ => none
  | _+1,[] => some none
  | f+1,(k,v)::rs => match read k with
    | none => some (some (k,(k,v)::rs))
    | some q => let u := q.head!.2; let g : Int := Int.gcd u v; let c := u/g
                if c=0 then none else act read f (mixSafe (-(v/g)) q c ((k,v)::rs))
theorem act_eq (read : Nat → Option Row) (f : Nat) (r : Row) : act read f r = action read f r := by
  induction f generalizing r with
  | zero => rfl
  | succ f ih =>
    cases r with
    | nil => rfl
    | cons p rs =>
      obtain ⟨k,v⟩ := p
      cases h : read k with
      | none => simp only [act,action,h]
      | some q => simp only [act,action,h,ih,mix_correct]
def check (d : Data) (p : Row × Nat) : Bool :=
  let A := fun i => lookupT none i d.1
  let birth := fun k => lookupT 0 k d.2
  (act (view birth A p.2) 1024 (addS 1 p.1 []) == some (A p.2)) && valid birth p.2 (A p.2)
theorem check_eq (d : Data) : check d = chk d := by
  funext p; simp only [check,chk,rowCheck,act_eq]
end E6Sp4InstantonComplex.Q4Replay.Lane.Fast
