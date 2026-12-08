import Lemmas.DelFourReplay
namespace F4Sp3Sp1InstantonComplex.DelFour
open Lean Elab Command
private def ws : Array ℤ := #[85,53,77,45,83,51,75,43,65,63,68,60,80,48,-85,-53,-77,-45,-83,-51,-75,-43,-65,-63,-68,-60,-80,-48]
private def wh : Array ℤ := #[0,2,2,0,8,8,0,32,32,3,3,5,5,15,15,17,17,12,12,20,20,0,128,-128]
def quickGroups (d : Fin 28) : Array Args := Id.run do
 let mut acc := Array.replicate 1024 ([] : Args)
 for g in [0:24] do
  if [2,5,8,10,12,14,16,18,20].contains g then continue
  for i in [0:28] do
   if i == d.val then continue
   for j in [i+1:28] do
    if j == d.val then continue
    let h := wh[g]!; let s := ws[i]! + ws[j]!; let x := (i*28+j)*24+g
    let w := s+h
    acc := acc.modify (w+512).toNat ((x,w)::·)
    if h != 0 && g < 21 then
     let w := s-h
     acc := acc.modify (w+512).toNat ((x,w)::·)
 return acc.map List.reverse
private def num (i : ℕ) := Syntax.mkNumLit (toString i)
private def chkName (base : Name) (i j : Nat) := mkIdent (base.appendAfter ("_"++toString i++"_"++toString j))
elab "delFourQuick " target:ident d:num a:num b:num cap:num : command => do
 let dv := d.getNat; let av := a.getNat; let bv := b.getNat
 let gs := quickGroups (Fin.ofNat 28 dv)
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
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
delFourQuick tail0 0 170 260 40
end F4Sp3Sp1InstantonComplex.DelFour
