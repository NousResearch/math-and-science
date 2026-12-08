import Lemmas.QuartZeroFullMinorData
namespace E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Fast
open Sparse
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false
inductive Tree where
| leaf (a b : Nat)
| node (l r : Tree)
deriving Lean.ToExpr, Inhabited
def mkT (f : Nat → Bits) : Nat → Nat → Nat → Tree
| 0,i,_ => .leaf (f i).1 (f i).2
| h+1,i,s => .node (mkT f h i (s+s)) (mkT f h (i+s) (s+s))
def get (t : Tree) (i : Nat) : Bits := match t with
| .leaf a b => (a,b)
| .node l r => if i%2=0 then get l (i/2) else get r (i/2)
def mkQ (j : Nat) := mkT (fun i => if i < p then func i else (0,0)) 8 (256*j) 1
def tab : Nat → Tree
| 0 => eval% mkQ 0
| 1 => eval% mkQ 1
| 2 => eval% mkQ 2
| 3 => eval% mkQ 3
| 4 => eval% mkQ 4
| 5 => eval% mkQ 5
| 6 => eval% mkQ 6
| 7 => eval% mkQ 7
| _ => eval% mkQ 8
def ipack (j : Nat) := (List.range 128).foldr (fun i t => (t<<<22)+nids[128*j+i]?.getD 0) 0
def iseg : Array Nat := eval% ((List.range 15).map ipack).toArray
def id (i : Nat) := ((iseg[i/128]?.getD 0) >>> (22*(i%128))) % 4194304
def fn (k : Nat) := let j := k%p; get (tab (j/256)) (j%256)
def runF (i : Nat) := let c := id i; Large.testID false w (Large.decode c) && image fn (idRow c) == (1<<<i,0)
def b (i n : Nat) := (List.range' i n).all runF
#eval (List.range 1820).all runF
end E8E7Sp1InstantonComplex.Replay.QuartNum.ZeroFull.Fast
