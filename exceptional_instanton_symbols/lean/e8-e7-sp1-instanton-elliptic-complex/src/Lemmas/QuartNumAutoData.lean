import Lemmas.QuartNumDelFour
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def tags : List Nat := Id.run do
  let mut t : Std.TreeSet Nat := ∅
  for g in List.finRange 136 do
    let v := gw g
    for a in [1:112] do
      for b in [a+1:112] do
        let w := v+wt a+wt b
        let dg := fun i : Nat => (w >>> (5*i)) % 32
        if dg 1 ≤ dg 0 && dg 3 ≤ dg 2 && dg 4 ≤ dg 3 && dg 5 ≤ dg 4 && dg 6 ≤ dg 5 && dg 7 ≤ dg 6 then t := t.insert w
  return t.toList
def group (lo hi : Nat) := tags.filter fun w => let n := (MP.aids true w).length; lo ≤ n && n ≤ hi
def vals (l : List Nat) := l.map fun w => (w,(Sparse.rank? 200 (MP.rows true w)).getD 10000)
def small : List (Nat × Nat) := eval% vals (group 2 13)
def band (k : Nat) := (small.drop (10*k)).take 10
def med : List (Nat × Nat) := eval% vals (group 14 62)
def midband (k : Nat) := (med.drop (3*k)).take 3
theorem separated : small.length = 201 ∧ ((small ++ med).map Prod.fst).Nodup := by decide +kernel
end E8E7Sp1InstantonComplex.Replay.QuartNum.LowDel
