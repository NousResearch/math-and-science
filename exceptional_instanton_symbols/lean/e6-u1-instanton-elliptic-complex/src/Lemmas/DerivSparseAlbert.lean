import Lemmas.DerivSparseOct
namespace E6InstantonComplex.DSp
/-- Integer coefficients of a single octonion grade. Diagonal slots count only in grade zero. -/
structure W where
 p : O
 a : ℤ
 b : ℤ
 c : ℤ
 x : ℤ
 y : ℤ
 z : ℤ
def dg (p : O) (v : ℤ) := if p=0 then v else 0
noncomputable def emb (r : ℝ) (u : W) : Albert := ⟨r*dg u.p u.a,r*dg u.p u.b,r*dg u.p u.c,sx u.p (r*u.x),sx u.p (r*u.y),sx u.p (r*u.z)⟩
def cd (p q : O) (a b x y v w : ℤ) := 2*(dg p a * dg q b + x*y + v*w)
def co (p q : O) (a b c d x y z t : ℤ) := fs p q * sg p * sg q * x*y + fs q p * sg q * sg p * z*t + dg p a * b + dg q c * d
def prod (u v : W) : W := ⟨u.p ^^^ v.p,cd u.p v.p u.a v.a u.z v.z u.y v.y,cd u.p v.p u.b v.b u.z v.z u.x v.x,cd u.p v.p u.c v.c u.y v.y u.x v.x,co u.p v.p (u.b+u.c) v.x (v.b+v.c) u.x u.z v.y v.z u.y,co u.p v.p (u.c+u.a) v.y (v.c+v.a) u.y u.x v.z v.x u.z,co u.p v.p (u.a+u.b) v.z (v.a+v.b) u.z u.y v.x v.y u.x⟩
lemma xor0 : ∀ p q : O, (p ^^^ q = 0) ↔ p=q := by decide
lemma zxor (p : O) : 0 ^^^ p = p := by rw [Fin.xor_comm, Fin.xor_zero]
private theorem diag_rule (p q : O) (r s : ℝ) (a b x y v w : ℤ) :
  r*dg p a*(s*dg q b) + odot (sx p (r*x)) (sx q (s*y)) + odot (sx p (r*v)) (sx q (s*w)) = r*s/2 * dg (p ^^^ q) (cd p q a b x y v w) := by
  simp only [dot_sx, dg, cd, xor0]; split_ifs <;> simp_all <;> ring
private theorem oct_rule (p q k : O) (r s : ℝ) (a a' b c c' d x y z t : ℤ) :
 (1/2:ℝ) * (omul (oconj (sx p (r*x))) (oconj (sx q (s*y))) k + omul (oconj (sx q (s*z))) (oconj (sx p (r*t))) k + (r*dg p a + r*dg p a') * sx q (s*b) k + (s*dg q c + s*dg q c') * sx p (r*d) k) = sx (p ^^^ q) (r*s/2 * (co p q (a+a') b (c+c') d x y z t:ℝ)) k := by
  simp only [conj_sx, om_sx, Fin.xor_comm q p, co]; unfold sx dg
  by_cases hp : p=0 <;> by_cases hq : q=0 <;> simp_all only [ite_true, ite_false, zxor, Fin.xor_zero, Int.cast_zero, mul_zero, add_zero, zero_mul] <;> split_ifs <;> simp_all <;> ring
/-- Exact, scaled Jordan multiplication on any homogeneous inputs. -/
theorem prod_eval (u v : W) (r s : ℝ) : jmul (emb r u) (emb s v) = emb (r*s/2) (prod u v) := by
  unfold jmul emb prod; congr 1 <;> first | apply diag_rule | funext k; apply oct_rule
end E6InstantonComplex.DSp
