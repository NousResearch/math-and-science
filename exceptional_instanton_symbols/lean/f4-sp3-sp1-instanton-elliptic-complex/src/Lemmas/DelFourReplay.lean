import Lemmas.DelFourWitness
namespace F4Sp3Sp1InstantonComplex.DelFour
open C3Sparse ZRows Lean Elab Command
abbrev Args := List (ℕ × ℤ)
def ids : List ℕ := (List.range 24).flatMap fun g => (List.range 28).flatMap fun i => ((List.range 28).filter (i < ·)).map fun j => (i*28+j)*24+g
def groups (d : U) : Array Args := Id.run do
 let mut acc := Array.replicate 1024 ([] : Args)
 for x in ids do
  let p := decodeIx x
  unless p.2.2.val ≤ (wpartner p.2.2).val do continue
  let r := deleted d p
  for w in ((r.map (fun q => wtkey q.1)).eraseDups) do
   let k := (w+512).toNat
   acc := acc.modify k ((x,w)::·)
 return acc.map List.reverse
def argsPack (l : Args) := l.foldr (fun q z => z*33554432 + q.1*1024 + (q.2+512).toNat) 0
def argsRead : ℕ → ℕ → Args
| 0,_ => []
| n+1,z => (z%33554432/1024,((z%1024:ℕ):ℤ)-512)::argsRead n (z/33554432)
private def keepIndependent (d : U) (l : Args) : Args := Id.run do
 let mut t : D := ∅; let mut out : Args := []
 for q in l do
  let s := DeleteRank.red t 100 (DeleteRank.norm (part d q.2 (decodeIx q.1)))
  if s.size > t.size then out := q::out
  t := s
 return out.reverse
structure Chunk where
 a : ℕ
 b : ℕ
 l : Args
def chunks (d : U) (gs : Array Args) (a b cap : ℕ) : Array Chunk := Id.run do
 let mut out := #[]; let mut curr : Args := []; let mut start := a
 for wi in [a:b] do
  let l := keepIndependent d (gs.getD wi [])
  if curr.length > 0 && curr.length+l.length > cap then
   out := out.push ⟨start,wi,curr⟩; curr := []; start := wi
  curr := curr++l
 return out.push ⟨start,b,curr⟩
private def num (i : ℕ) := Syntax.mkNumLit (toString i)
private def chkName (base : Name) (i j : Nat) := mkIdent (base.appendAfter ("_"++toString i++"_"++toString j))
elab "delFourReplay " target:ident d:num a:num b:num cap:num : command => do
 let dv := d.getNat; let av := a.getNat; let bv := b.getNat
 let gs := groups (Fin.ofNat 28 dv)
 let cs := chunks (Fin.ofNat 28 dv) gs av bv cap.getNat
 let mut stage : Array (Nat × Nat × Nat × Ident) := #[]
 for c in cs do
  let n := c.l.length; let id := chkName target.getId c.a c.b
  let raw := num (argsPack c.l); let nn := num n; let aa := num c.a; let bb := num c.b
  elabCommand (← `(theorem $id : Witness (C4a.map (erase $d)) $aa $bb $nn := by exact ofBlock _ _ _ _ (argsRead $nn $raw) (by decide +kernel)))
  stage := stage.push (c.a,c.b,n,id)
 while stage.size > 1 do
  let mut next := #[]
  for i in [:((stage.size+1)/2)] do
   let (u,v,n,left) := stage[2*i]!
   if h : 2*i+1 < stage.size then
    let (_,z,m,right) := stage[2*i+1]
    let id := chkName target.getId u z
    let uu := num u; let zz := num z; let nn := num (n+m)
    elabCommand (← `(theorem $id : Witness (C4a.map (erase $d)) $uu $zz $nn := by exact joinW $left $right (by decide) (by decide)))
    next := next.push (u,z,n+m,id)
   else next := next.push (u,v,n,left)
  stage := next
 let (_,_,n,id) := stage[0]!
 let nn := num n
 elabCommand (← `(theorem $target : Witness (C4a.map (erase $d)) $a $b $nn := $id))
theorem replay_sound {d : U} {a b n : ℕ} (h : Witness (C4a.map (erase d)) a b n) : n ≤ Module.finrank ℂ (C4a.map (erase d)) := lowerW h
end F4Sp3Sp1InstantonComplex.DelFour
