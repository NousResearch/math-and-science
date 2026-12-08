import Mathlib

namespace Spin10InstantonComplex.SparseRank
abbrev Col (I : Type*) := List (I × ℚ)
variable {I : Type*} [DecidableEq I]
/-- Entries at repeated keys add; the input need not be sorted or normalized. -/
def coord (i : I) : Col I → ℚ
  | [] => 0
  | (j,b)::xs => (if i = j then b else 0) + coord i xs
/-- Add one entry, dropping a cancelled entry rather than storing a zero. -/
def bump (i : I) (a : ℚ) : Col I → Col I
  | [] => if a = 0 then [] else [(i,a)]
  | (j,b)::xs => if i = j then (if a+b = 0 then xs else (j,a+b)::xs) else (j,b)::bump i a xs

theorem coord_bump (r i : I) (a : ℚ) (xs : Col I) :
    coord r (bump i a xs) = (if r = i then a else 0) + coord r xs := by
  induction xs with
  | nil => by_cases h : a = 0 <;> simp [bump,coord,h]
  | cons p xs ih =>
    rcases p with ⟨j,b⟩
    by_cases hij : i = j
    · subst j
      by_cases hz : a+b = 0 <;> by_cases hr : r = i <;> simp [bump,coord,hz,hr] <;> linarith
    · simp only [bump,if_neg hij,coord,ih]; abel

def axpy (a : ℚ) : Col I → Col I → Col I
  | [], y => y
  | (j,b)::xs, y => bump j (a*b) (axpy a xs y)

theorem coord_axpy (i : I) (a : ℚ) (x y : Col I) :
    coord i (axpy a x y) = a * coord i x + coord i y := by
  induction x with
  | nil => simp [axpy,coord]
  | cons p xs ih =>
    rcases p with ⟨j,b⟩
    simp only [axpy,coord_bump,coord,ih]
    split <;> ring

def clear (i : I) (p x : Col I) : Col I :=
  if coord i x = 0 then x else axpy (-(coord i x / coord i p)) p x

theorem coord_clear (r i : I) (p x : Col I) :
    coord r (clear i p x) = coord r x - (coord i x / coord i p) * coord r p := by
  by_cases h : coord i x = 0 <;> simp [clear,h,coord_axpy] <;> ring

theorem coord_clear_self {i : I} {p : Col I} (hp : coord i p ≠ 0) (x : Col I) :
    coord i (clear i p x) = 0 := by
  rw [coord_clear, div_mul_cancel₀ _ hp, sub_self]

def pivot? (x : Col I) : Option I :=
  (x.find? (fun p => decide (coord p.1 x ≠ 0)) ).map Prod.fst

theorem pivot_some {x : Col I} {i : I} (h : pivot? x = some i) : coord i x ≠ 0 := by
  unfold pivot? at h
  cases e : x.find? (fun p => decide (coord p.1 x ≠ 0)) with
  | none => rw [e] at h; contradiction
  | some p =>
    rw [e] at h
    have he : p.1 = i := Option.some.inj h
    subst i
    exact of_decide_eq_true (List.find?_some (p := fun t : I × ℚ => decide (coord t.1 x ≠ 0)) e)

theorem coord_of_absent {i : I} (x : Col I) (h : ∀ p ∈ x, p.1 ≠ i) : coord i x = 0 := by
  induction x with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨j,b⟩
    have hji := h (j,b) (by simp)
    simp [coord,Ne.symm hji,ih (fun t ht => h t (by simp [ht]))]

theorem pivot_none {x : Col I} (h : pivot? x = none) (i : I) : coord i x = 0 := by
  unfold pivot? at h
  have hn : x.find? (fun p => decide (coord p.1 x ≠ 0)) = none := by simpa using h
  by_contra hne
  have ha : ∀ p ∈ x, p.1 ≠ i := by
    intro p hp he
    exact (List.find?_eq_none.mp hn p hp) (by simpa [he] using hne)
  exact hne (coord_of_absent x ha)

variable (K : Type*) [Field K] [CharZero K]
def value (x : Col I) : I → K := fun r => (coord r x : K)

theorem value_clear (i : I) (p x : Col I) :
    value K (clear i p x) = value K x - ((coord i x / coord i p : ℚ) : K) • value K p := by
  funext r
  simp [value,coord_clear]
end Spin10InstantonComplex.SparseRank
