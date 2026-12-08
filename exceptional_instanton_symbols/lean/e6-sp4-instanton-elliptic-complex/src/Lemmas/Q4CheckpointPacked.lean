import Lemmas.Q4CheckpointRank
namespace E6Sp4InstantonComplex.Q4Checkpoint
open ThreeEC
/-- The witness generator is untrusted. Truncation, hash collisions, or failed elimination cannot prove a wrong answer: rowCheck certifies its output. -/
def packTerm (p : ℕ × ℤ) : ℕ := 1 + 512*p.1 + (match p.2 with | .ofNat n => 2*n | .negSucc n => 2*n+1)
def packRow (r : Row) : ℕ := r.foldr (fun p u => packTerm p + (u <<< 32)) 0
def unpack : ℕ → ℕ → Row
  | 0,_ => []
  | n+1,w => if w=0 then [] else
    let p := (w % 4294967296)-1; let z := p%512
    (p/512, if z%2=0 then (z/2 : ℕ) else Int.negSucc (z/2)) :: unpack n (w >>> 32)
/-- The first array contains one packed row per source (0 for a skip); the second is a sparse inverse index. -/
abbrev Payload := Array Nat × Array Nat
def payload (f : ℕ) (rows : List Row) : Payload := Id.run do
  let mut t : Tab := ∅
  let mut vals := #[]
  let mut idx := Array.replicate 257 0
  for r in rows do
    let a := (action (fun k => t[k]?) f (addS 1 r [])).getD none
    if let some (k,q) := a then
      let h := k%257
      idx := idx.set! h ((idx[h]! <<< 40) + 4096*k + vals.size)
      vals := vals.push (packRow q)
    else vals := vals.push 0
    t := commit t a
  return (vals,idx)
def probe : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | f+1,w,k => if w=0 then 0 else
    let p := w % 1099511627776
    if p/4096 = k then p%4096 else probe f (w >>> 40) k
def packedBirth (d : Payload) (k : ℕ) := probe 64 (d.2.getD (k%257) 0) k
def packedAct (d : Payload) (i : ℕ) : Act :=
  match unpack 512 (d.1.getD i 0) with
  | [] => none
  | p :: ps => some (p.1,p::ps)
/-- Nondependent-source-indexed convenience checker. -/
def checkAt {α : Type} (d : Payload) (f : ℕ) (row : α → Row) (xs : List α) (i : ℕ) : Bool :=
  match xs[i]? with | none => false | some x => rowCheck f (packedBirth d) (packedAct d) i (row x)
theorem rank_from_packed {α : Type} (f : ℕ) (row : α → Row) (d : Payload) (xs : List α)
    (hc : ∀ i : Fin xs.length, checkAt d f row xs i.val = true) :
    rank? f (xs.map row) = some ((List.range xs.length).countP (fun n => (packedAct d n).isSome)) := by
  apply rank_from_rows f row (packedBirth d) (packedAct d) xs
  intro i; simpa only [checkAt,List.getElem?_eq_getElem i.isLt] using hc i
end E6Sp4InstantonComplex.Q4Checkpoint
