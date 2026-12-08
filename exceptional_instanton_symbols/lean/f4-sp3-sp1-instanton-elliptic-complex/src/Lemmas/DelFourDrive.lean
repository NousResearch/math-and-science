import Lemmas.DelFourFast
namespace F4Sp3Sp1InstantonComplex.DelFour
open Lean Elab Command
private def mkNum' (n : Nat) := Syntax.mkNumLit (toString n)
private def keepFast (d : Fin 28) (l : Args) : Args := Id.run do
 let mut t : D := ∅; let mut out : Args := []
 for q in l do
  let s := DeleteRank.red t 100 (DeleteRank.norm (fpart d q.2 (decodeIx q.1)))
  if s.size > t.size then out := q::out
  t := s
 return out.reverse
def fastChunks (d : Fin 28) (a b cap : ℕ) : Array Chunk := Id.run do
 let gs := quickGroups d; let mut out := #[]; let mut curr : Args := []; let mut start := a
 for wi in [a:b] do
  let l := keepFast d (gs.getD wi [])
  if !curr.isEmpty && curr.length+l.length > cap then
   out := out.push ⟨start,wi,curr⟩; curr := []; start := wi
  curr := curr++l
 return out.push ⟨start,b,curr⟩
elab "dfReplay " target:ident d:num a:num b:num cap:num : command => do
 let cs := fastChunks (Fin.ofNat 28 d.getNat) a.getNat b.getNat cap.getNat
 let nm (i j : Nat) := mkIdent (target.getId.appendAfter ("_"++toString i++"_"++toString j))
 let mut stage : Array (Nat × Nat × Nat × Ident) := #[]
 for c in cs do
  let n := c.l.length; let id := nm c.a c.b
  let raw := mkNum' (argsPack c.l); let nn := mkNum' n; let aa := mkNum' c.a; let bb := mkNum' c.b
  elabCommand (← `(theorem $id : Witness (C4a.map (erase $d)) $aa $bb $nn := by exact fastBlock _ _ _ _ (argsRead $nn $raw) (by decide +kernel)))
  stage := stage.push (c.a,c.b,n,id)
 while stage.size > 1 do
  let mut next := #[]
  for i in [:((stage.size+1)/2)] do
   let (u,v,n,left) := stage[2*i]!
   if h : 2*i+1 < stage.size then
    let (_,z,m,right) := stage[2*i+1]; let id := nm u z
    let uu := mkNum' u; let zz := mkNum' z; let nn := mkNum' (n+m)
    elabCommand (← `(theorem $id : Witness (C4a.map (erase $d)) $uu $zz $nn := by exact joinW $left $right (by decide) (by decide)))
    next := next.push (u,z,n+m,id)
   else next := next.push (u,v,n,left)
  stage := next
 let (_,_,n,id) := stage[0]!; let nn := mkNum' n
 elabCommand (← `(theorem $target : Witness (C4a.map (erase $d)) $a $b $nn := $id))
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
dfReplay mid8 8 510 514 50
end F4Sp3Sp1InstantonComplex.DelFour
