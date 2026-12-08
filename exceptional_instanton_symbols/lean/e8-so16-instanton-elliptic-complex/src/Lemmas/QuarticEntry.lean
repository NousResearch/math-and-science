import Lemmas.WeightBlocks
namespace E8So16InstantonComplex
def quarticRelZ (g : Fin 120) (i j : Fin 128) : ℤ := bSgn (splitMask i) * splitOp g (splitMask i ^^^ 255) (splitMask j)
def axisDeltaZ (a i : Fin 128) : ℤ := if i=a then 1 else 0
private lemma axis_eq (a i : Fin 128) : axis a i = (axisDeltaZ a i : ℂ) := by by_cases h : i=a <;> simp [axis,axisDeltaZ,h,Pi.single_eq_of_ne]
def pairAltZ (a b i j : Fin 128) : ℤ := axisDeltaZ a i * axisDeltaZ b j - axisDeltaZ a j * axisDeltaZ b i
def quarticEntryZ (t : IncTuple 4) (a b : Fin 128) (g : Fin 120) : ℤ :=
  let p := fun i j : Fin 4 => pairAltZ a b (t.val i) (t.val j)
  let q := fun i j : Fin 4 => quarticRelZ g (t.val i) (t.val j)
  p 0 1 * q 2 3 - p 0 2 * q 1 3 + p 0 3 * q 1 2 + p 1 2 * q 0 3 - p 1 3 * q 0 2 + p 2 3 * q 0 1
private def qface {k : ℕ} (t : IncTuple (k+1)) (j : Fin (k+1)) : IncTuple k := ⟨t.1 ∘ j.succAbove,t.2.comp (Fin.strictMono_succAbove j)⟩
private lemma point {k : ℕ} (a : Fin 128) (u : CF k) (t : IncTuple (k+1)) : cwedge k (axis a) u t = ∑ j, (-1:ℂ)^j.val * (axisDeltaZ a (t.val j) : ℂ) * u (qface t j) := by simp only [← axis_eq]; rfl
private lemma point4 (f : Fin (1+2+1) → ℂ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
private lemma point3 (f : Fin (0+2+1) → ℂ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f
private lemma sf (t : IncTuple 2) (g : Fin 120) : splitForm g t = (quarticRelZ g (t.val 0) (t.val 1) : ℂ) := rfl
set_option maxHeartbeats 800000 in
theorem wedgeCol_two_entryZ (t : IncTuple 4) (a b : Fin 128) (g : Fin 120) : wedgeCol 2 (a,b,g) t = (quarticEntryZ t a b g : ℂ) := by
  simp only [wedgeCol,point, point4, point3,sf, qface,Function.comp_apply, quarticEntryZ, pairAltZ, Int.cast_add,Int.cast_sub,Int.cast_mul]
  norm_num [Fin.succAbove,Fin.lt_def,Fin.castSucc,Fin.succ]
  ring
lemma quarticEntryZ_swap (t : IncTuple 4) (a b : Fin 128) (g : Fin 120) : quarticEntryZ t a b g = -quarticEntryZ t b a g := by unfold quarticEntryZ pairAltZ; ring
lemma quarticEntryZ_diag (t : IncTuple 4) (a : Fin 128) (g : Fin 120) : quarticEntryZ t a a g = 0 := by have h := quarticEntryZ_swap t a a g; omega
end E8So16InstantonComplex
