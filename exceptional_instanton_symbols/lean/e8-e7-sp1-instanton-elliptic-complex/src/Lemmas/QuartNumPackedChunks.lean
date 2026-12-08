import Lemmas.QuartNumChunkProof
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.Chunks
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
def encEntry (z : Nat × ℤ) := ((2*z.2.natAbs+(if z.2<0 then 1 else 0)) <<< 28)+z.1+1
def encRow (r : Row) := r.foldr (fun p t => (t <<< 80)+encEntry p) 0
def unRow : Nat → Nat → Row
| 0, _ => []
| m+1, n => if n=0 then [] else let c := n%(2^80)-1; let v := c >>> 28; (c%(2^28),if v%2 = 1 then -(v/2:Nat) else (v/2:Nat)) :: unRow m (n >>> 80)
abbrev Pk := List (Nat × Nat)
def encSnap (s : Snap) : Pk := s.map fun (k,r) => (k,encRow r)
def unSnap (s : Pk) : Snap := s.map fun (k,n) => (k,unRow 2048 n)
def snap (f : Nat) (rs : List Row) (n : Nat) : Pk := encSnap (((build f ∅ (rs.take n)).getD ∅).toList)
def check (f n m : Nat) (rs : List Row) (a b : Pk) := (build f (table (unSnap a)) ((rs.drop n).take m)).map Std.TreeMap.toList == some (table (unSnap b)).toList
def State (rs : List Row) (n : Nat) (a : Pk) := Agrees (rs.take n) (table (unSnap a))
lemma start (rs : List Row) : State rs 0 [] := empty
lemma step {f n m : Nat} {rs : List Row} {a b : Pk} (h : State rs n a) (hc : check f n m rs a b = true) : State rs (n+m) b := by
  unfold State; rw [List.take_add]; exact advance h _ f _ (beq_iff_eq.mp hc)
lemma conclude {rs : List Row} {n rank : Nat} {b : Pk} (h : State rs n b) (hl : rs.length ≤ n) (hg : good (table (unSnap b)) = true) (hr : (table (unSnap b)).size = rank) : Module.finrank ℂ (space rs) = rank := by
  unfold State at h; rw [List.take_of_length_le hl] at h; exact (finish h hg).trans hr
end E8E7Sp1InstantonComplex.Replay.QuartNum.Chunks
