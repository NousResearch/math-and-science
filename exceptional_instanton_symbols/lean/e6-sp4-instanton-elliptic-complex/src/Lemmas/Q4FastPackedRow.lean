import Lemmas.Q4FastCubicData
namespace E6Sp4InstantonComplex.Q4Replay
open ThreeRow
private abbrev Lanes := ThreeEC.Row × ThreeEC.Row × ThreeEC.Row × ThreeEC.Row
private def push (i : Nat) (r : Lanes) (q : Q4FastDigit) : Lanes :=
  let (a,b,c,v) := q
  if i < a then ((i+42*(a+42*(b+42*c)),v)::r.1,r.2) else
  if i = a then r else
  if i < b then (r.1,(a+42*(i+42*(b+42*c)),-v)::r.2.1,r.2.2) else
  if i = b then r else
  if i < c then (r.1,r.2.1,(a+42*(b+42*(i+42*c)),v)::r.2.2.1,r.2.2.2) else
  if i = c then r else (r.1,r.2.1,r.2.2.1,(a+42*(b+42*(c+42*i)),-v)::r.2.2.2)
private def slot (i : Nat) (s : Fin 4) (q : Q4FastDigit) : ThreeEC.Row :=
  let a:=q.1; let b:=q.2.1; let c:=q.2.2.1; let v:=q.2.2.2
  if s=0 then (if i < a then [(i+42*(a+42*(b+42*c)),v)] else []) else
  if s=1 then (if a < i ∧ i < b then [(a+42*(i+42*(b+42*c)),-v)] else []) else
  if s=2 then (if b < i ∧ i < c then [(a+42*(b+42*(i+42*c)),v)] else []) else
  (if c < i then [(a+42*(b+42*(c+42*i)),-v)] else [])
private def parts (i : Nat) (l : List Q4FastDigit) : Lanes := (l.flatMap (slot i 0), l.flatMap (slot i 1), l.flatMap (slot i 2), l.flatMap (slot i 3))
set_option maxHeartbeats 1500000 in
private theorem push_eq (i : Nat) (q : Q4FastDigit) (r : Lanes) (h : q4FastSorted q = true) : push i r q = (slot i 0 q ++ r.1,slot i 1 q ++ r.2.1,slot i 2 q ++ r.2.2.1,slot i 3 q ++ r.2.2.2) := by
  obtain ⟨a,b,c,v⟩ := q
  change decide (a < b ∧ b < c) = true at h
  have ⟨hab,hbc⟩ := of_decide_eq_true h
  have H : i < a ∨ i = a ∨ (a < i ∧ i < b) ∨ i = b ∨ (b < i ∧ i < c) ∨ i = c ∨ c < i := by omega
  rcases H with h|h|h|h|h|h|h <;> simp (disch := omega) only [push,slot,ite_eq_left,ite_eq_right] <;> rfl
private theorem fold_eq (i : Nat) (l : List Q4FastDigit) (h : l.all q4FastSorted = true) : l.foldr (fun q r => push i r q) ([],[],[],[]) = parts i l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    obtain ⟨hq,hr⟩ := Bool.and_eq_true_iff.mp h
    rw [List.foldr_cons,ih hr,push_eq _ _ _ hq]
    simp [parts,List.flatMap_cons]
private def walk (i : Nat) : Nat → Nat → Lanes → Lanes
  | 0,_,r => r
  | n+1,z,r => if z=0 then r else walk i n (z >>> 22) (push i r (q4FastDigit z))
private theorem walk_eq (i n z : Nat) (r : Lanes) : walk i n z r = (q4FastDecode n z).foldl (push i) r := by
  induction n generalizing z r with
  | zero => rfl
  | succ n ih => by_cases h : z=0 <;> simp [walk,q4FastDecode,h,ih]
private def join (r : Lanes) := r.1 ++ (r.2.1 ++ (r.2.2.1 ++ r.2.2.2))
/-- Decode one checked cubic support, dispatch each entry once, and keep the canonical four insertion-position lanes. -/
def q4FastPackedRow (d : Bool) (x : Q4Raw) : ThreeEC.Row :=
  let r := join (walk x.1.val 14 (q4FastBits x.2.2 x.2.1) ([],[],[],[]))
  if d then clipCode r else r
attribute [local irreducible] fast3 q4FastBits q4FastDecode q4FastDigit
private theorem join_eq (i : U) (l : ThreeEC.Row) : join (parts i.val (l.map q4FastSplit)) = (List.ofFn (fun s : Fin 4 => l.flatMap (fun p => slot i.val s (q4FastSplit p)))).flatten := by
  simp [join,parts,List.ofFn_succ,List.flatMap_map]
theorem q4Fast_packed_eq (d : Bool) (x : Q4Raw) : q4FastPackedRow d x = fastRow d x := by
  obtain ⟨he,hs⟩ := q4Fast_cube_ok x.2.2 x.2.1
  rw [he,List.all_reverse] at hs
  simp only [q4FastPackedRow,walk_eq,he,List.foldl_reverse,fold_eq _ _ hs,join_eq]
  rfl
end E6Sp4InstantonComplex.Q4Replay
