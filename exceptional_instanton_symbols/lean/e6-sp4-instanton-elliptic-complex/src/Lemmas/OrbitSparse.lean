import Lemmas.OrbitEquiv
import Lemmas.ThreePairs
namespace E6Sp4InstantonComplex
open ThreeRow
abbrev OP := (Fin 42 × Fin 42) × ℤ
def ortTrans (col : Fin 42 → OrbitList) (q : OP) : List OP := (col q.1.1).flatMap fun a => (col q.1.2).filterMap fun b => if a.1=b.1 then none else if a.1<b.1 then some ((a.1,b.1),q.2*a.2*b.2) else some ((b.1,a.1),-(q.2*a.2*b.2))
private def ooRows (m : Fin 42) (i : Fin 42) : OrbitList := (List.finRange 42).filterMap fun j => let v := orbitCoeff (orbitMat m false j) i; if v=0 then none else some (j,v)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private def RT : List (List OrbitList) := eval% List.ofFn fun m => List.ofFn fun i => ooRows m i
def orbitRow (m i : Fin 42) : OrbitList := (RT.getD m.val []).getD i.val []
private def mix (m : Fin 42) (g : Fin 36) : List (Fin 36 × ℤ) := (List.finRange 36).filterMap fun h =>
  let (a,b) := symPairs.getD g.val (0,0)
  let (i,j) := symPairs.getD h.val (0,0)
  let u := orbit8 m false i; let v := orbit8 m false j
  let n := orbitCoeff u a * orbitCoeff v b + (if a=b then 0 else orbitCoeff u b * orbitCoeff v a)
  if n=0 then none else some (h,4*n)
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 8192 in
private def MT : List (List (List (Fin 36 × ℤ))) := eval% List.ofFn fun m => List.ofFn fun g => mix m g
def orbitMix (m : Fin 42) (g : Fin 36) := (MT.getD m.val []).getD g.val []
def orbitLHS (m : Fin 42) (g : Fin 36) := (pairs g).flatMap (ortTrans (orbitRow m))
def orbitRHS (m : Fin 42) (g : Fin 36) := (orbitMix m g).flatMap fun (h,c) => (pairs h).map fun (p,z) => (p,c*z)
local instance lex : LinearOrder (Fin 42 × Fin 42) := LinearOrder.lift' (fun p => p.1.val*42+p.2.val) (by intro a b h; apply Prod.ext <;> apply Fin.ext <;> dsimp at * <;> omega)
def orbitCheck (m : Fin 42) (g : Fin 36) := orbitNorm (orbitLHS m g) = orbitNorm (orbitRHS m g)
set_option maxHeartbeats 6000000 in
private theorem ch40 : ∀ g, orbitCheck 40 g := by unfold orbitCheck; decide +kernel
theorem orbitCheck_sound {m : Fin 42} {g : Fin 36} (h : orbitCheck m g) (p : Fin 42 × Fin 42) : orbitCoeff (orbitLHS m g) p = orbitCoeff (orbitRHS m g) p := by
  have h' := congrArg (fun l => @orbitCoeff _ lex.toDecidableEq l p) h
  simp only [orbitNorm_spec] at h'
  convert h' using 1 <;> congr 1
end E6Sp4InstantonComplex
