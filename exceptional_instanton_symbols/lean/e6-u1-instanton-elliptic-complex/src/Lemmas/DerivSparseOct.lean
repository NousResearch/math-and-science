import Lemmas.FiniteDerivSpan
namespace E6InstantonComplex
namespace DSp
abbrev O := Fin 8
abbrev J := Fin 27
def fs (p q : O) : ℤ := if ((![(0:ℕ),106,198,172,30,116,216,178] p).testBit q.val) then -1 else 1
lemma fano (p q : O) : fanoMul p q = ((fs p q : ℝ), p ^^^ q) := by
  fin_cases p <;> fin_cases q <;> apply Prod.ext <;> first | rfl | change (1:ℝ) = ((1:ℤ):ℝ); norm_num | change (-1:ℝ) = ((-1:ℤ):ℝ); norm_num
noncomputable def sx (p : O) (x : ℝ) : Octonion := fun k => if k=p then x else 0
def sg (p : O) : ℤ := if p=0 then 1 else -1
lemma conj_sx (p : O) (x : ℝ) : oconj (sx p x) = sx p ((sg p : ℝ)*x) := by
  funext k; by_cases h : k=p <;> by_cases hj : k=0 <;> by_cases hi : p=0 <;> simp_all [oconj,sx,sg]
lemma dot_sx (p q : O) (x y : ℝ) : odot (sx p x) (sx q y) = if p=q then x*y else 0 := by
  classical
  unfold odot
  rw [Finset.sum_eq_single p] <;> simp_all [sx]
lemma om_sx (p q : O) (x y : ℝ) : omul (sx p x) (sx q y) = sx (p ^^^ q) ((fs p q : ℝ)*x*y) := by
  funext k; unfold omul
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q] <;> simp_all [sx, fano, eq_comm]
  · intro l _ hl; simp [sx,hl]
  · simp
end DSp
open DSp
theorem fanoSparseSingleton (p q k : Fin 8) (x y : ℝ) : omul (Pi.single p x) (Pi.single q y) k = if k = p ^^^ q then (fanoMul p q).1 * x * y else 0 := by
  have ss (a : O) (b : ℝ) : (Pi.single a b : Octonion) = sx a b := by funext l; simp [Pi.single_apply,sx]
  rw [ss, ss, om_sx, fano]; rfl
end E6InstantonComplex
