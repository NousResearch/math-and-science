import Lemmas.Frozen
namespace E7Spin12Sp1InstantonComplex
noncomputable section
abbrev CF (k : ℕ) := IncTuple k → ℂ
def cwedge {k : ℕ} (x : Fin 64 → ℂ) : CF k →ₗ[ℂ] CF (k+1) where
  toFun a t := ∑ j : Fin (k+1), (-1:ℂ)^(j:ℕ) * x (t.val j) * a ⟨t.val ∘ j.succAbove,t.property.comp (Fin.strictMono_succAbove j)⟩
  map_add' u v := by ext; simp [mul_add, Finset.sum_add_distrib]
  map_smul' r a := by ext; simp [Finset.mul_sum, mul_left_comm]
def smask (i : Fin 64) := maskOf ⟨i.val / 2, by omega⟩
def sbit (m j : ℕ) := (m >>> j) &&& 1
def paritySign (x : ℕ) : ℤ := if x % 2 = 0 then 1 else -1
def pairs15 : List (ℕ × ℕ) := (List.range 6).flatMap fun j => ((List.range 6).filter (fun k => j < k)).map fun k => (j,k)
def splitEntry (g : Fin 69) (i j : Fin 64) : ℤ :=
  let n := smask j; let m := 63 ^^^ n; let t := j.val%2; let s := 1-t
  let β := -(paritySign t) * paritySign (pop6 (n &&& 21))
  let lv : ℤ := if g.val < 6 then (if smask i = m ∧ i.val%2 = s then paritySign (sbit m g.val) else 0)
    else if g.val < 66 then
      let a := g.val-6; let (u,v) := pairs15.getD (a/4) (0,1)
      if sbit m u = a%4/2 ∧ sbit m v = a%2 ∧ smask i = (m ^^^ (1 <<< u) ^^^ (1 <<< v)) ∧ i.val%2 = s then paritySign (pop6 (m &&& ((1 <<< u)-1)) + pop6 (m &&& ((1 <<< v)-1))) else 0
    else if g.val=66 then (if smask i=m ∧ i.val%2=s then paritySign s else 0)
    else if s=g.val-67 ∧ smask i=m ∧ i.val%2=t then 1 else 0
  β * lv
def splitForm (g : Fin 69) (t : IncTuple 2) : ℂ := splitEntry g (t.val 0) (t.val 1)
def C2s := Submodule.span ℂ (Set.range (fun g : Fin 66 => splitForm ⟨g.val,by omega⟩))
def C2a := Submodule.span ℂ (Set.range splitForm)
def csucc {k : ℕ} (S : Submodule ℂ (CF k)) := ⨆ x : Fin 64 → ℂ, S.map (cwedge x)
def C3a := csucc (k:=2) C2a
def C4a := csucc (k:=3) C3a
def cRank {k : ℕ} (S : Submodule ℂ (CF (k+1))) (x : Fin 64 → ℂ) := Module.finrank ℂ (LinearMap.range (S.mkQ.comp (cwedge x)))
def erase {k : ℕ} (i : Fin 64) : CF k →ₗ[ℂ] CF k where
  toFun a t := if ∃ j, t.val j = i then 0 else a t
  map_add' a b := by ext t; by_cases h : ∃ j, t.val j = i <;> simp [h]
  map_smul' r a := by ext t; by_cases h : ∃ j, t.val j = i <;> simp [h]
def wt (i : Fin 64) : ℤ := (smask i + 64*(i.val%2) : ℕ)
def Graded {k : ℕ} (S : Submodule ℂ (CF k)) := ∀ a ∈ S, ∀ w : ℤ, (fun t : IncTuple k => if (∑ j, wt (t.val j))=w then a t else 0) ∈ S
theorem split_linear {k : ℕ} : ∃ T : (Fin 64 → ℂ) →ₗ[ℂ] (CF k →ₗ[ℂ] CF (k+1)), ∀ x, T x = cwedge x := by
  refine ⟨{toFun := fun x => cwedge x, map_add' := ?_, map_smul' := ?_}, fun _ => rfl⟩
  · intro x y; ext a t; simp [cwedge,mul_add,add_mul,Finset.sum_add_distrib]
  · intro r x; ext a t; simp [cwedge,Finset.mul_sum,mul_left_comm,mul_assoc]
end
end E7Spin12Sp1InstantonComplex
