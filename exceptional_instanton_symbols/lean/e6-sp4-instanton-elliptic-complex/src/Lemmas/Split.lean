import Lemmas.Frozen
namespace E6Sp4InstantonComplex
noncomputable section
abbrev CV := Fin 42 → ℂ
abbrev CF (k : ℕ) := IncTuple k → ℂ
def cwedge {k : ℕ} (x : CV) : CF k →ₗ[ℂ] CF (k+1) where
  toFun a t := ∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * x (t.val j) * a ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩
  map_add' u v := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := by ext; simp [Finset.mul_sum, mul_left_comm]
def sCol (i : Fin 42) : List (List ℕ × ℤ) :=
  if i.val < 16 then [((List.range 4).map (fun b => 2*b + i.val / (2^(3-b)) % 2),1)]
  else if i.val < 40 then
    let n := i.val - 16
    let (a,b) := blkPairs6.getD (n/4) (0,1)
    let r := (List.range 4).filter (fun k => k != a && k != b)
    let m (j : ℕ) := (List.range 8).filter (fun z => z = 2*a+(n/2)%2 || z = 2*b+n%2 || z/2 = j)
    [(m (r.getD 0 0),1),(m (r.getD 1 0),-1)]
  else (basisTerms i).map (fun u => (u.1,u.2.1))
def symPairs := (List.range 8).flatMap (fun a => ((List.range 8).filter (fun b => a ≤ b)).map (fun b => (a,b)))
def symAct (a b : ℕ) : ℕ × ℕ × ℤ := (a ^^^ 1,b,if a%2=0 then 1 else -1)
def splitEntry (g : Fin 36) (i j : Fin 42) : ℤ :=
  let (a,b) := symPairs.getD g.val (0,0)
  let acts := if a=b then [symAct a b] else [symAct a b,symAct b a]
  ((sCol i).flatMap fun (r,z) => (sCol j).flatMap fun (s,h) => acts.map fun (u,v,c) =>
    match replaceElem u v s with
    | none => 0
    | some (t,e) => if t=compList r then z*h*c*e*wedge4Sign r t else 0).sum
def splitForm (g : Fin 36) (t : IncTuple 2) : ℂ := splitEntry g (t.val 0) (t.val 1)
def C2a := Submodule.span ℂ (Set.range splitForm)
def csucc {k : ℕ} (S : Submodule ℂ (CF k)) := ⨆ x : CV, S.map (cwedge x)
def C3a := csucc (k:=2) C2a
def C4a := csucc (k:=3) C3a
def cRank {k : ℕ} (S : Submodule ℂ (CF (k+1))) (x : CV) := Module.finrank ℂ (LinearMap.range (S.mkQ.comp (cwedge x)))
def erase {k : ℕ} : CF k →ₗ[ℂ] CF k where
  toFun a t := if ∃ j, t.val j = 0 then 0 else a t
  map_add' a b := by ext t; by_cases h : ∃ j, t.val j = 0 <;> simp [h]
  map_smul' r a := by ext t; by_cases h : ∃ j, t.val j = 0 <;> simp [h]
def axis : CV := Pi.single 0 1
def RankTriple (z : CV) := (cRank C2a z,cRank C3a z,cRank C4a z)
theorem split_linear {k : ℕ} : ∃ T : CV →ₗ[ℂ] (CF k →ₗ[ℂ] CF (k+1)), ∀ x, T x = cwedge x := by
  refine ⟨{toFun := fun x => cwedge x, map_add' := ?_, map_smul' := ?_}, fun _ => rfl⟩
  · intro x y; ext a t; simp [cwedge,mul_add,add_mul,Finset.sum_add_distrib]
  · intro r x; ext a t; simp [cwedge,Finset.mul_sum,mul_left_comm,mul_assoc]
end
end E6Sp4InstantonComplex
