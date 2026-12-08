import Lemmas.DelMediumParts
namespace E8So16InstantonComplex.DelMedium
open Sparse QuarticSparse
abbrev D := List (Fin Size × Row Size)
abbrev Ops := List (ℕ × ℤ × ℤ)
abbrev C := List (Ops × Option (Fin Size))
def reduce (d : D) (x : Row Size) : Ops → Option (Row Size)
| [] => some x
| (j,a,b)::os => if a=0 then none else (d[j]?).bind fun p => reduce d (blend a b x p.2) os
def feed (d : D) : List (Row Size) → C → Option D
| [], [] => some d
| x::xs, (os, k)::s => (reduce d x os).bind fun y => match k with
  | none => if y.isEmpty then feed d xs s else none
  | some i => feed ((i,y)::d) xs s
| _,_ => none

def triangular (f : Std.TreeSet ℕ) : D → Bool
| [] => true
| (k,x)::s => (val x k != 0) && x.all (fun q => !f.contains q.1.val) && triangular (f.insert k.val) s

def solve (x : List (Row Size)) (s : C) := (feed [] x s).bind fun d => if triangular ∅ d.reverse then some d.length else none

def propose (l : List (Row Size)) (ks : List (Fin Size)) : C := Id.run do
  let mut d : List (Fin Size × Row Size) := []
  let mut todo := ks
  let mut out : C := []
  for x in l do
    let mut y := x
    let mut os : Ops := []
    let mut j := d.length
    for (i,p) in d do
      j := j-1
      let a := val p i; let b := -(val y i)
      if b != 0 then
        os := (j,a,b) :: os
        y := blend a b y p
    if y.isEmpty then out := (os.reverse,none) :: out else
      let i := todo.head!
      d := d ++ [(i,y)]
      todo := todo.tail!
      out := (os.reverse,some i) :: out
  return out.reverse
open Lean Elab Term
open private keys from Lemmas.DelMediumParts
elab "dmRecipe " c:num : term => do
  let l := fastInput true (deletedDecode8 c.getNat)
  return toExpr (propose l (keys 280 (l.map boxed)))

theorem reduce_mem (d : D) (x y : Row Size) (os : Ops) (h : reduce d x os = some y)
    (S : Submodule ℂ (Fin Size → ℂ)) (hd : ∀ p ∈ d, vec p.2 ∈ S) : vec y ∈ S ↔ vec x ∈ S := by
  induction os generalizing x with
  | nil => simp only [reduce,Option.some.injEq] at h; rw [h]
  | cons op os ih =>
    obtain ⟨j,a,b⟩ := op
    by_cases ha : a=0
    · simp [reduce,ha] at h
    · cases hj : d[j]? with
      | none => simp [reduce,ha,hj] at h
      | some p =>
        simp only [reduce,ha,↓reduceIte,hj,Option.bind_some] at h
        rw [ih _ h,vec_blend]
        have hp : vec p.2 ∈ S := hd p (List.mem_of_getElem? hj)
        have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha
        rw [S.add_mem_iff_left (S.smul_mem _ hp),S.smul_mem_iff hn]
end E8So16InstantonComplex.DelMedium
