import Lemmas.FockSymmetry
namespace E8So16InstantonComplex
noncomputable section
abbrev CV := Fin 128 → ℂ
abbrev CF (k : ℕ) := IncTuple k → ℂ
def canonical (i : Fin 128) := maskOf ⟨i.val % 64, Nat.mod_lt _ (by decide)⟩
def splitMask (i : Fin 128) := if i.val < 64 then canonical i else canonical i ^^^ 255
def colMask (i : Fin 128) (s : Bool) := if s then canonical i ^^^ 255 else canonical i
def colVal (i : Fin 128) (s : Bool) : ℂ := if s then (bSgn (canonical i) : ℂ) * (if i.val < 64 then 1 else -Complex.I) else (if i.val < 64 then 1 else Complex.I)
def compactK (g : Fin 120) (a b : ℕ) : ℂ := let z := so16FockEntry g (a ^^^ 255) b; (bSgn a : ℂ) * ((z.1 : ℂ) + (z.2 : ℂ) * Complex.I)
def CompactCongruence : Prop := ∀ (g : Fin 120) (r c : Fin 128), (∑ i : Bool, ∑ j : Bool, colVal r i * compactK g (colMask r i) (colMask c j) * colVal c j) = 2 * (so16Entry g r c : ℂ)
def splitOp (g : Fin 120) (t s : ℕ) : ℤ :=
  if g.val < 8 then (if t = s then (if (s >>> g.val) % 2 = 1 then 1 else -1) else 0) else
  let idx := g.val - 8
  let (a,b) := pairs28.getD (idx / 4) (0,1)
  match idx % 4 with
  | 0 => quadElem true a false b t s
  | 1 => quadElem true b false a t s
  | 2 => quadElem true a true b t s
  | _ => quadElem false a false b t s
def splitForm (g : Fin 120) : CF 2 := fun t => ((bSgn (splitMask (t.1 0)) * splitOp g (splitMask (t.1 0) ^^^ 255) (splitMask (t.1 1)) : ℤ) : ℂ)
def cwedge (k : ℕ) (x : CV) : CF k →ₗ[ℂ] CF (k+1) where
  toFun u t := ∑ j : Fin (k+1), (-1:ℂ) ^ (j:ℕ) * x (t.1 j) * u ⟨t.1 ∘ j.succAbove, t.2.comp (Fin.strictMono_succAbove j)⟩
  map_add' u v := by ext t; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by ext t; simp [Finset.mul_sum, mul_left_comm]
def splitIdeal : (k : ℕ) → Submodule ℂ (CF k)
  | 0 => ⊥
  | 1 => ⊥
  | 2 => Submodule.span ℂ (Set.range splitForm)
  | n+3 => Submodule.span ℂ {z | ∃ (x : CV) (u : CF (n+2)), u ∈ splitIdeal (n+2) ∧ z = cwedge (n+2) x u}
def rowFilter {k : ℕ} (p : IncTuple k → Prop) : CF k →ₗ[ℂ] CF k := by
  classical
  exact { toFun := fun u t => if p t then u t else 0, map_add' := by intro u v; ext t; by_cases h : p t <;> simp [h], map_smul' := by intro c u; ext t; by_cases h : p t <;> simp [h] }
def notDeleted {k : ℕ} (d : Bool) (t : IncTuple k) : Prop := d = false ∨ ∀ j, t.1 j ≠ 0
def idealDim (k : ℕ) (d : Bool) := Module.finrank ℂ ((splitIdeal k).map (rowFilter (notDeleted d)))
def splitRank (k : ℕ) (x : CV) := Module.finrank ℂ ↥(splitIdeal (k+1) ⊔ LinearMap.range (cwedge k x)) - Module.finrank ℂ (splitIdeal (k+1))
def axis (m : Fin 128) : CV := Pi.single m 1
def mass {k : ℕ} (t : IncTuple k) (b : Fin 8) := ∑ j : Fin k, (splitMask (t.1 j) >>> b.val) % 2
abbrev Weight (k : ℕ) := Fin 8 → Fin (k+1)
def blockTotal (k : ℕ) (d : Bool) := ∑ w : Weight k, Module.finrank ℂ ((splitIdeal k).map (rowFilter (fun t => notDeleted d t ∧ ∀ i, mass t i = (w i).val)))
def HammingHomogeneous : Prop := ∀ (m : Fin 128) (g : Fin 120) (s t : IncTuple 2), splitForm g s ≠ 0 → splitForm g t ≠ 0 → (∑ j : Fin 2, pop8 (splitMask (s.1 j) ^^^ splitMask m)) = ∑ j : Fin 2, pop8 (splitMask (t.1 j) ^^^ splitMask m)
def SplitBridge : Prop := Module.finrank ℝ so16Subspace = idealDim 2 false ∧ Module.finrank ℝ W3 = idealDim 3 false ∧ ∃ f : V → CV, (∀ x, x ≠ 0 → f x ≠ 0) ∧ ∀ x, Module.finrank ℝ (LinearMap.range (d0 x)) = splitRank 0 (f x) ∧ Module.finrank ℝ (LinearMap.range (d1 x)) = splitRank 1 (f x) ∧ Module.finrank ℝ (LinearMap.range (d2 x)) = splitRank 2 (f x) ∧ Module.finrank ℝ (LinearMap.range (d3 x)) = splitRank 3 (f x)
private theorem cmasks : ∀ i : Fin 128, canonical i < 256 ∧ pop8 (canonical i) % 2 = 0 ∧ canonical i ^^^ 255 < 256 ∧ pop8 (canonical i ^^^ 255) % 2 = 0 ∧ bSgn (canonical i ^^^ 255) = bSgn (canonical i) ∧ (bSgn (canonical i) = 1 ∨ bSgn (canonical i) = -1) := by decide +kernel
set_option maxHeartbeats 1500000 in
theorem fermion_congruence : CompactCongruence := by
  intro g r c
  obtain ⟨_,_,_,_,er,sr⟩ := cmasks r
  obtain ⟨hc,ec,hc',ec',bc,sc⟩ := cmasks c
  have h1 := fock_conjugate g (canonical r) (canonical c) hc ec
  have h2 := fock_conjugate g (canonical r) (canonical c ^^^ 255) hc' ec'
  rw [Nat.xor_xor_cancel_right,bc] at h2
  simp only [Fintype.sum_bool,colVal,colMask,compactK,ite_true,ite_false,Bool.false_eq_true,Nat.xor_xor_cancel_right,er]
  have el (i : Fin 128) : maskOf ⟨i.val%64, Nat.mod_lt _ (by decide)⟩ = canonical i := rfl
  simp only [so16Entry,el,h1,h2]
  by_cases hr : r.val < 64 <;> by_cases hc64 : c.val < 64 <;> rcases sr with sr|sr <;> rcases sc with sc|sc <;>
    apply Complex.ext <;> simp [hr,hc64,sr,sc, Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im] <;> ring
end
end E8So16InstantonComplex
