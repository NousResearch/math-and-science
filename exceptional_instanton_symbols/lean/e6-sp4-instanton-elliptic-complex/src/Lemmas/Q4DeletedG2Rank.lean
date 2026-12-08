import Lemmas.Q4Deleted30CheckFast
namespace E6Sp4InstantonComplex.Q4Replay.Lane.Fast
open ThreeEC Q4Checkpoint
def buildFast (fuel : Nat) (t : Tab) : List Row → Option Tab
  | [] => some t
  | r :: rs => (act (fun k => t[k]?) fuel (addS 1 r [])).bind (fun a => buildFast fuel (commit t a) rs)
theorem build_eq (fuel : Nat) (t : Tab) (rs : List Row) : buildFast fuel t rs = build fuel t rs := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [buildFast,build,act_eq,red_oracle t (fun k => t[k]?) (fun _ => rfl)]
    cases action (fun k => t[k]?) fuel (addS 1 r []) <;> simp [ih]
def rankFast (fuel : Nat) (rs : List Row) : Option Nat := (buildFast fuel ∅ rs).bind (fun t => if good t then some t.size else none)
theorem rank_eq (fuel : Nat) (rs : List Row) : rankFast fuel rs = rank? fuel rs := by simp only [rankFast,rank?,build_eq]
end E6Sp4InstantonComplex.Q4Replay.Lane.Fast
