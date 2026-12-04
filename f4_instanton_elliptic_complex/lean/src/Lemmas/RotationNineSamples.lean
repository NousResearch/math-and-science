import Lemmas.AlbertBilinearModel
import Lemmas.OrbitPolynomialSamples
open Polynomial
namespace F4InstantonComplex
private abbrev den (z : ℝ) := (1+z^2)^2
private lemma p0 {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) : OrbitPoly E 4 (fun z => den z • x) := by
  convert (OrbitPoly.term (E:=E) ((1+X^2)^2 : Polynomial ℝ) (n:=4) (by compute_degree) x) using 1; funext z; congr 1; simp [den,eval_pow,eval_add]
private lemma p1 {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) : OrbitPoly E 4 (fun z : ℝ => (-8*z^2) • x) := by
  convert (OrbitPoly.term (E:=E) (-8*X^2 : Polynomial ℝ) (n:=4) (by compute_degree; decide) x) using 1; funext z; congr 1; norm_num [eval_pow,eval_mul,eval_neg]
private lemma p2 {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) : OrbitPoly E 4 (fun z : ℝ => (2*z*(1-z^2)) • x) := by
  convert (OrbitPoly.term (E:=E) (2*X*(1-X^2) : Polynomial ℝ) (n:=4) (by compute_degree; decide) x) using 1; funext z; congr 1; norm_num [eval_pow,eval_mul,eval_sub]
private lemma p3 {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) : OrbitPoly E 4 (fun z : ℝ => ((-2)*z^2*(1+z^2)) • x) := by
  convert (OrbitPoly.term (E:=E) (-2*X^2*(1+X^2) : Polynomial ℝ) (n:=4) (by compute_degree) x) using 1; funext z; congr 1; norm_num [eval_pow,eval_mul,eval_add,eval_neg]
private lemma p4 {E : Type*} [AddCommGroup E] [Module ℝ E] (x : E) : OrbitPoly E 4 (fun z : ℝ => (2*z*(1+z^2)) • x) := by
  convert (OrbitPoly.term (E:=E) (2*X*(1+X^2) : Polynomial ℝ) (n:=4) (by compute_degree; decide) x) using 1; funext z; congr 1; norm_num [eval_pow,eval_mul,eval_add]
private lemma psum {E J : Type*} [AddCommGroup E] [Module ℝ E] (s : Finset J) (f : J → ℝ → E) (h : ∀ j, OrbitPoly E 4 (f j)) : OrbitPoly E 4 (fun z => ∑ j ∈ s, f j z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using p0 (0 : E)
  | @insert j s hj ih => simpa [Finset.sum_insert hj] using (h j).add ih
private theorem num_polynomial_V (i : Fin 26) (x : V) : OrbitPoly V 4 (fun z => den z • rotationOperator i z x) := by
  classical
  let A := (diffCoeff i x) • diffV i + (coordV i x) • eVec i
  let B := (diffCoeff i x) • ((-2 : ℝ) • eVec i) + (coordV i x) • ((2 : ℝ) • diffV i)
  let U (j : Fin 26) := coordV j x • eVec j
  let W (j : Fin 26) := coordV j x • mixedColumn i j
  let m (j : Fin 26) (z : ℝ) : V := if mixedSlot i j then (-2*z^2*(1+z^2)) • U j + (2*z*(1+z^2)) • W j else 0
  have hm (j : Fin 26) : OrbitPoly V 4 (m j) := by
    by_cases hj : mixedSlot i j
    · simpa only [m,hj,ite_true] using (p3 (U j)).add (p4 (W j))
    · simpa [m,hj] using p0 (0 : V)
  convert (((p0 x).add (p1 A)).add (p2 B)).add (psum Finset.univ m hm) using 1
  funext z
  have hd : 1+z^2 ≠ 0 := by positivity
  simp only [rotationOperator,add_apply,smul_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply,sum_apply]
  change den z • (x + (-8*z^2/den z) • A + (2*z*(1-z^2)/den z) • B + _) = _
  rw [smul_add, smul_add, smul_add, Finset.smul_sum, smul_smul, smul_smul]
  congr 1
  · congr 1
    · congr 1; congr 1; field_simp [den,hd]
    · congr 1; field_simp [den,hd]
  · apply Finset.sum_congr rfl; intro j _
    by_cases hj : mixedSlot i j
    · simp only [m,hj,ite_true,ContinuousLinearMap.smulRight_apply,smul_add,smul_smul,U,W]; congr 1 <;> congr 1 <;> field_simp [den,hd]
      all_goals ring
    · simp [m,hj]
private lemma polyLift (i : Fin 26) (p : AC) : OrbitPoly AC 4 (fun z => den z • liftOp (rotationOperator i z) p) := by
  have h := (p0 ((p.1,0) : AC)).add ((num_polynomial_V i p.2).linear (LinearMap.inr ℝ ℝ V))
  convert h using 1; funext z; apply Prod.ext <;> simp [liftOp]
theorem rotation_product_of_nine (i : Fin 26) (hf : ∀ (k : Fin 9) (j l : Unit ⊕ Fin 26), let F := rotationOperator i (k.val : ℝ); liftOp F (cMul (certBasis j) (certBasis l)) = cMul (liftOp F (certBasis j)) (liftOp F (certBasis l))) (z : ℝ) (p q : AC) : liftOp (rotationOperator i z) (cMul p q) = cMul (liftOp (rotationOperator i z) p) (liftOp (rotationOperator i z) q) := by
  let a (z : ℝ) := liftOp (rotationOperator i z)
  let f (z : ℝ) := den z • (den z • a z (cMul p q))
  let g (z : ℝ) := coordJordan (den z • a z p) (den z • a z q)
  have hs : OrbitPoly ℝ 4 den := by simpa using p0 (1:ℝ)
  have hF : OrbitPoly AC 8 f := hs.bilinear (polyLift i (cMul p q)) (LinearMap.lsmul ℝ AC)
  have hG : OrbitPoly AC 8 g := (polyLift i p).bilinear (polyLift i q) coordJordan
  have gg (t : ℝ) : g t = den t • (den t • cMul (a t p) (a t q)) := by simp [g,map_smul,coordJordan,LinearMap.smul_apply]
  have hh := orbit_polynomial_samples certBasis hF hG (fun k => by rw [gg]; dsimp only [f]; rw [show a (k.val : ℝ) (cMul p q) = cMul (a _ p) (a _ q) from orbit_product_of_basis _ (hf k) p q]) z
  rw [gg] at hh
  have hd : den z ≠ 0 := by dsimp [den]; positivity
  exact (smul_right_injective AC hd) ((smul_right_injective AC hd) hh)
end F4InstantonComplex
