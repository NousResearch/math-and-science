import Lemmas.FrameData
namespace F4InstantonComplex
namespace FrameCert
structure QA where
  a : ℚ
  b : ℚ
  c : ℚ
  x : Fin 8 → ℚ
  y : Fin 8 → ℚ
  z : Fin 8 → ℚ
def sign (i j : Fin 8) : ℚ := if i=0 ∨ j=0 ∨ (i.val,j.val) ∈ [(1,2),(2,3),(3,1),(1,4),(4,5),(5,1),(1,7),(7,6),(6,1),(2,4),(4,6),(6,2),(2,5),(5,7),(7,2),(3,4),(4,7),(7,3),(3,6),(6,5),(5,3)] then 1 else -1
set_option maxHeartbeats 1500000 in
theorem sign_spec (i j : Fin 8) : (fanoMul i j).1 = (sign i j : ℝ) ∧ (fanoMul i j).2.val = i.val ^^^ j.val := by
  fin_cases i <;> fin_cases j <;> norm_num [fanoMul, sign]
def qo (x y : Fin 8 → ℚ) (k : Fin 8) : ℚ := ∑ i : Fin 8, ∑ j : Fin 8, if i.val ^^^ j.val = k.val then sign i j * x i * y j else 0
def qc (x : Fin 8 → ℚ) (i : Fin 8) : ℚ := if i=0 then x 0 else -x i
def qd (x y : Fin 8 → ℚ) : ℚ := ∑ i, x i * y i
def qm (X Y : QA) : QA where
  a := X.a * Y.a + qd X.z Y.z + qd X.y Y.y
  b := X.b * Y.b + qd X.z Y.z + qd X.x Y.x
  c := X.c * Y.c + qd X.y Y.y + qd X.x Y.x
  x i := (qo (qc X.z) (qc Y.y) i + qo (qc Y.z) (qc X.y) i + (X.b+X.c)*Y.x i + (Y.b+Y.c)*X.x i)/2
  y i := (qo (qc X.x) (qc Y.z) i + qo (qc Y.x) (qc X.z) i + (X.c+X.a)*Y.y i + (Y.c+Y.a)*X.y i)/2
  z i := (qo (qc X.y) (qc Y.x) i + qo (qc Y.y) (qc X.x) i + (X.a+X.b)*Y.z i + (Y.a+Y.b)*X.z i)/2
structure Rep (s : ℝ) (X : QA) (A : Albert) : Prop where
  a : (X.a:ℝ) = s*A.a
  b : (X.b:ℝ) = s*A.b
  c : (X.c:ℝ) = s*A.c
  x (i) : (X.x i:ℝ) = s*A.x i
  y (i) : (X.y i:ℝ) = s*A.y i
  z (i) : (X.z i:ℝ) = s*A.z i
abbrev ORp (s:ℝ) (x : Fin 8 → ℚ) (a : Octonion) := ∀ i, (x i:ℝ) = s*a i
private theorem qc_spec {s x a} (h : ORp s x a) : ORp s (qc x) (oconj a) := by
  intro i; simp only [qc,oconj]; split <;> simp [h]
private theorem qd_spec {s t x y a b} (hx : ORp s x a) (hy : ORp t y b) : (qd x y : ℝ) = (s*t)*odot a b := by
  simp only [qd,odot,Rat.cast_sum,Rat.cast_mul,hx,hy,Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
private theorem qo_spec {s t x y a b} (hx : ORp s x a) (hy : ORp t y b) : ORp (s*t) (qo x y) (omul a b) := by
  intro k; simp only [qo,omul,Rat.cast_sum,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
  have he : (fanoMul i j).2 = k ↔ i.val ^^^ j.val = k.val := by rw [← (sign_spec i j).2,Fin.val_inj]
  by_cases e : i.val ^^^ j.val = k.val <;> simp [he,e,(sign_spec i j).1,hx,hy] <;> ring
theorem qm_spec {s t X Y A B} (h : Rep s X A) (g : Rep t Y B) : Rep (s*t) (qm X Y) (jmul A B) := by
  constructor <;> (try intro i) <;> simp only [qm,jmul,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,h.a,h.b,h.c,h.x,h.y,h.z,g.a,g.b,g.c,g.x,g.y,g.z,qd_spec h.z g.z,qd_spec h.y g.y,qd_spec h.x g.x,qo_spec (qc_spec h.z) (qc_spec g.y),qo_spec (qc_spec g.z) (qc_spec h.y),qo_spec (qc_spec h.x) (qc_spec g.z),qo_spec (qc_spec g.x) (qc_spec h.z),qo_spec (qc_spec h.y) (qc_spec g.x),qo_spec (qc_spec g.y) (qc_spec h.x)] <;> ring
end FrameCert
end F4InstantonComplex
