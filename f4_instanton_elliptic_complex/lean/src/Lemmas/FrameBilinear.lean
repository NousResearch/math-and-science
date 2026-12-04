import Lemmas.FrameData
namespace F4InstantonComplex
private theorem oe (A B : Albert) (ha : A.a=B.a) (hb : A.b=B.b) (hc : A.c=B.c) (hx : ∀ i,A.x i=B.x i) (hy : ∀ i,A.y i=B.y i) (hz : ∀ i,A.z i=B.z i) : A=B := by cases A; cases B; congr <;> (funext i; first | exact hx i | exact hy i | exact hz i)
private theorem oa (x y : Octonion) : oconj (fun i => x i+y i) = fun i => oconj x i+oconj y i := by funext i; simp [oconj]; split <;> ring
private theorem os (t : ℝ) (x : Octonion) : oconj (fun i => t*x i) = fun i => t*oconj x i := by funext i; simp [oconj]
private theorem ma (x y z : Octonion) (k) : omul (fun i => x i+y i) z k = omul x z k + omul y z k := by simp only [omul,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; split <;> ring
private theorem ms (t : ℝ) (x z : Octonion) (k) : omul (fun i => t*x i) z k = t*omul x z k := by simp only [omul,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; split <;> ring
private theorem ma' (x y z : Octonion) (k) : omul z (fun i => x i+y i) k = omul z x k + omul z y k := by simp only [omul,← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; split <;> ring
private theorem ms' (t : ℝ) (x z : Octonion) (k) : omul z (fun i => t*x i) k = t*omul z x k := by simp only [omul,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; split <;> ring
private theorem da (x y z : Octonion) : odot (fun i => x i+y i) z = odot x z+odot y z := by simp [odot,add_mul,Finset.sum_add_distrib]
private theorem ds (t : ℝ) (x z : Octonion) : odot (fun i => t*x i) z = t*odot x z := by simp [odot,Finset.mul_sum,mul_assoc]
theorem jm_add (A B X : Albert) : jmul (Albert.add A B) X = Albert.add (jmul A X) (jmul B X) := by apply oe <;> (try intro i) <;> simp only [jmul,Albert.add,da,oa,ma,ma'] <;> ring
theorem jm_smul (t : ℝ) (A X : Albert) : jmul (Albert.smul t A) X = Albert.smul t (jmul A X) := by apply oe <;> (try intro i) <;> simp only [jmul,Albert.smul,ds,os,ms,ms'] <;> ring
theorem ta_add (v w : V) : toAlbert (v+w) = Albert.add (toAlbert v) (toAlbert w) := by apply oe <;> (try intro i) <;> simp [toAlbert,Albert.add] <;> ring
theorem ta_smul (t : ℝ) (v : V) : toAlbert (t • v) = Albert.smul t (toAlbert v) := by apply oe <;> (try intro i) <;> simp [toAlbert,Albert.smul] <;> ring
private theorem subadd (a b c d : Albert) : Albert.sub (Albert.add a b) (Albert.add c d) = Albert.add (Albert.sub a c) (Albert.sub b d) := by apply oe <;> (try intro i) <;> simp only [Albert.sub,Albert.add] <;> ring
private theorem subscale (t : ℝ) (a b : Albert) : Albert.sub (Albert.smul t a) (Albert.smul t b) = Albert.smul t (Albert.sub a b) := by apply oe <;> (try intro i) <;> simp only [Albert.sub,Albert.smul] <;> ring
private theorem jm_add' (X A B : Albert) : jmul X (Albert.add A B) = Albert.add (jmul X A) (jmul X B) := by rw [product_comm,jm_add,product_comm A,product_comm B]
private theorem jm_smul' (X : Albert) (t : ℝ) (A : Albert) : jmul X (Albert.smul t A) = Albert.smul t (jmul X A) := by rw [product_comm,jm_smul,product_comm A]
theorem derForm_add (A B X : V) : derivForm (A+B) X = derivForm A X + derivForm B X := by ext p; simp only [derivForm,ta_add,jderiv,jm_add,jm_add',subadd,PiLp.add_apply]; change 1/2 * jtrace (Albert.add _ _) = 1/2 * jtrace _ + 1/2 * jtrace _; simp only [jtrace,Albert.add]; ring
theorem derForm_smul (t : ℝ) (A X : V) : derivForm (t • A) X = t • derivForm A X := by ext p; simp only [derivForm,ta_smul,jderiv,jm_smul,jm_smul',subscale,PiLp.smul_apply]; change 1/2 * jtrace (Albert.smul t _) = t * (1/2 * jtrace _); simp only [jtrace,Albert.smul]; ring
theorem derForm_swap (X Y : V) : derivForm X Y = -derivForm Y X := by
  ext p; simp only [derivForm,jderiv,PiLp.neg_apply]; change (1/2:ℝ)*jtrace (jmul (Albert.sub _ _) _) = -(1/2*jtrace (jmul (Albert.sub _ _) _)); simp [jtrace,jmul,Albert.sub,odot,sub_mul,Finset.sum_sub_distrib]; ring
noncomputable def derMap (Y : V) : V →ₗ[ℝ] Form 2 where
  toFun X := derivForm X Y
  map_add' X Z := derForm_add X Z Y
  map_smul' t X := derForm_smul t X Y
theorem derForm_expand (X Y : V) : derivForm X Y = ∑ i : Fin 26, X i • derivForm (eVec i) Y := by
  let b := EuclideanSpace.basisFun (Fin 26) ℝ
  have t := congrArg (derMap Y) (b.toBasis.sum_repr X)
  simp only [map_sum,map_smul] at t
  change derMap Y X = _; rw [← t]; apply Finset.sum_congr rfl; intro i _; change (b.toBasis.equivFun X i) • derMap Y (b i) = _
  rw [OrthonormalBasis.coe_toBasis_repr]; simp [b,EuclideanSpace.basisFun_apply,derMap,eVec,EuclideanSpace.single]
end F4InstantonComplex
