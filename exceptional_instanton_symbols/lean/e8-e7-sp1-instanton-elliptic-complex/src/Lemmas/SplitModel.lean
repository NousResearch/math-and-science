import Lemmas.Model
import Lemmas.LiteralReality
namespace E8E7Sp1InstantonComplex
noncomputable section
abbrev CV := Fin 112 → ℂ
abbrev CF (k : ℕ) := IncTuple k → ℂ
def pairIx (i : Fin 112) : Fin 28 := ⟨i.val%28, Nat.mod_lt _ (by decide)⟩
def tneg (i : Fin 112) := decide (56 ≤ i.val)
def dneg (i : Fin 112) := decide (28 ≤ i.val%56)
def flipIx (i : Fin 112) : Fin 112 := ⟨(if tneg i then 0 else 56) + (if dneg i then 0 else 28) + (i.val%28), by split <;> split <;> omega⟩
def bSign (i : Fin 112) : ℤ := if tneg i = dneg i then 1 else -1
def colIx (i : Fin 112) (s : Bool) : Fin 112 := let j : Fin 112 := ⟨i.val%56, by omega⟩; if s then flipIx j else j
def colVal (i : Fin 112) (s : Bool) : ℂ := (if s then (if dneg i then -1 else 1) else 1) * (if tneg i then (if s then -Complex.I else Complex.I) else 1)
def compactK (g : Fin 136) (a b : Fin 112) : ℂ := let z := e7sp1Complex g (flipIx a) b; (bSign a : ℂ) * ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
def CompactCongruence : Prop := ∀ (g : Fin 136) (r c : Fin 112), (∑ i : Bool, ∑ j : Bool, colVal r i * compactK g (colIx r i) (colIx c j) * colVal c j) = 2 * (e7sp1Entry g r c : ℂ)
def splitOp (g : Fin 136) (r c : Fin 112) : ℤ :=
  let p := pairIx r
  let q := pairIx c
  if g.val < 133 then
    if tneg r != tneg c then 0 else
    if g.val < 7 then
      if r ≠ c then 0 else
      let (a,b) := pairOf p
      let v : ℤ := (if a=g.val ∨ b=g.val then 1 else 0) - (if a=7 ∨ b=7 then 1 else 0)
      if dneg r then -v else v
    else if g.val < 63 then
      if dneg r != dneg c then 0 else
      let n := g.val-7
      let (a,b) := pairs28.getD (n/2) (0,1)
      let (h,j) := if n%2=0 then (a,b) else (b,a)
      if dneg r then -(sl8PairElem h j q p) else sl8PairElem h j p q
    else
      if dneg r = dneg c then 0 else
      let n := g.val-63
      let s₀ := canon35.getD (n/2) [0,1,2,3]
      let s := if n%2=0 then s₀ else compList s₀
      if dneg r then invSign s (compList s) * e7BlockB (compList s) p q else e7BlockB s p q
  else if r.val%56 ≠ c.val%56 then 0
  else if g.val=133 then (if tneg r != tneg c then 0 else if tneg r then -1 else 1)
  else if g.val=134 then (if !tneg r && tneg c then 1 else 0)
  else if tneg r && !tneg c then 1 else 0
def splitForm (g : Fin 136) : CF 2 := fun t => ((bSign (t.1 0) * splitOp g (flipIx (t.1 0)) (t.1 1) : ℤ) : ℂ)
def cwedge (k : ℕ) (x : CV) : CF k →ₗ[ℂ] CF (k+1) where
  toFun u t := ∑ j : Fin (k+1), (-1:ℂ) ^ (j:ℕ) * x (t.1 j) * u ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' u v := by ext t; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by ext t; simp [Finset.mul_sum, mul_left_comm]
def splitIdeal (e7only : Bool) : (k : ℕ) → Submodule ℂ (CF k)
  | 0 => ⊥
  | 1 => ⊥
  | 2 => Submodule.span ℂ {u | ∃ g : Fin 136, (e7only = false ∨ g.val < 133) ∧ u = splitForm g}
  | n+3 => Submodule.span ℂ {z | ∃ (x : CV) (u : CF (n+2)), u ∈ splitIdeal e7only (n+2) ∧ z = cwedge (n+2) x u}
def rowFilter {k : ℕ} (p : IncTuple k → Prop) : CF k →ₗ[ℂ] CF k := by
  classical
  exact { toFun := fun u t => if p t then u t else 0, map_add' := by intro u v; ext t; by_cases h : p t <;> simp [h], map_smul' := by intro c u; ext t; by_cases h : p t <;> simp [h] }
def notDeleted {k : ℕ} (d : Bool) (t : IncTuple k) : Prop := d = false ∨ ∀ j, t.1 j ≠ 0
def idealDim (e : Bool) (k : ℕ) (d : Bool) := Module.finrank ℂ ((splitIdeal e k).map (rowFilter (notDeleted d)))
def splitRank (k : ℕ) (x : CV) := Module.finrank ℂ ↥(splitIdeal false (k+1) ⊔ LinearMap.range (cwedge k x)) - Module.finrank ℂ (splitIdeal false (k+1))
def axis (m : Fin 112) : CV := Pi.single m 1
def distance (m i : Fin 112) : ℕ :=
  let (a,b) := pairOf (pairIx m)
  let (c,d) := pairOf (pairIx i)
  let n : ℤ := (if c=a ∨ c=b then 1 else 0) + (if d=a ∨ d=b then 1 else 0)
  let s : ℤ := if dneg m = dneg i then 1 else -1
  let h : ℤ := if tneg m = tneg i then 1 else -1
  (7 - (s*(4*n-2)+h)).toNat
def Homog : Prop := ∀ (m : Fin 112) (g : Fin 136) (s t : IncTuple 2), splitForm g s ≠ 0 → splitForm g t ≠ 0 → (∑ j : Fin 2, distance m (s.1 j)) = ∑ j : Fin 2, distance m (t.1 j)
def SplitBridge : Prop := Module.finrank ℝ e7Subspace = idealDim true 2 false ∧ Module.finrank ℝ e7sp1Subspace = idealDim false 2 false ∧ Module.finrank ℝ W3_e7 = idealDim true 3 false ∧ Module.finrank ℝ W3 = idealDim false 3 false ∧ ∃ f : V → CV, (∀ x, x ≠ 0 → f x ≠ 0) ∧ ∀ x, Module.finrank ℝ (LinearMap.range (d0 x)) = splitRank 0 (f x) ∧ Module.finrank ℝ (LinearMap.range (d1 x)) = splitRank 1 (f x) ∧ Module.finrank ℝ (LinearMap.range (d2 x)) = splitRank 2 (f x) ∧ Module.finrank ℝ (LinearMap.range (d3 x)) = splitRank 3 (f x)
open Literal
private theorem ix_eta : ∀ i, ix (tneg i) (dneg i) (pairIx i) = i := by decide +kernel
private theorem col_ix : ∀ t d p s, colIx (ix t d p) s = ix s (if s then !d else d) p := by decide +kernel
private theorem flip_ix : ∀ t d p, flipIx (ix t d p) = ix (!t) (!d) p := by decide +kernel
private theorem sign_ix : ∀ t d p, bSign (ix t d p) = (if t=d then 1 else -1) := by decide +kernel
private theorem t_ix : ∀ t d p, tneg (ix t d p) = t := by decide +kernel
private theorem d_ix : ∀ t d p, dneg (ix t d p) = d := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem compact_congruence : CompactCongruence := by
  intro g r c
  rw [← ix_eta r, ← ix_eta c]
  generalize tneg r = t; generalize dneg r = d; generalize pairIx r = p
  generalize tneg c = u; generalize dneg c = e; generalize pairIx c = q
  have hA := matrix_reality g false d false e p q
  have hB := matrix_reality g false d true (!e) p q
  simp only [Fintype.sum_bool, colVal, col_ix, d_ix, t_ix, compactK, flip_ix, sign_ix, e7sp1Entry, mod_ix, small_ix, copy_ix]
  cases t <;> cases u <;> cases d <;> cases e <;> simp [sc] at hA hB ⊢ <;> rw [hA,hB] <;> apply Complex.ext <;> simp [part_ix,Complex.mul_re,Complex.mul_im] <;> ring
end
end E8E7Sp1InstantonComplex
