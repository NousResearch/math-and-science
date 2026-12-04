import Lemmas.FrameQA
namespace F4InstantonComplex
open FrameCert
namespace FrameCert
def δ (n m : ℕ) : ℚ := if m = n then 1 else 0
def u (i : Fin 26) : QA := ⟨δ i 0 + δ i 1, -δ i 0 + δ i 1, -2*δ i 1, fun j => δ i (2+j.val), fun j => δ i (10+j.val), fun j => δ i (18+j.val)⟩
noncomputable def scale (i : Fin 26) : ℝ := if i=1 then Real.sqrt 3 else 1
def weight (i : Fin 26) : ℚ := if i=1 then 3 else 1
theorem scale_pos (i) : 0 < scale i := by unfold scale; split <;> positivity
theorem scale_sq (i) : (weight i : ℝ) = scale i * scale i := by
  unfold weight scale; split <;> norm_num [← sq]
private theorem ev (i j : Fin 26) : eVec i j = if j.val=i.val then 1 else 0 := by
  change (Pi.single i 1 : Fin 26 → ℝ) j = _; simp [Pi.single_apply,Fin.val_inj]
theorem u_spec (i) : Rep (scale i) (u i) (toAlbert (eVec i)) := by
  have hroot : Real.sqrt 3 ≠ 0 := by positivity
  by_cases e : i = 1
  · subst i; constructor <;> (try intro j) <;> norm_num [u,toAlbert,δ,ev,scale,hroot] <;> first | field_simp [hroot] | (split_ifs <;> first | omega | norm_num)
  · have hn : 1 ≠ i.val := by intro h; exact e (Fin.ext h.symm)
    constructor <;> (try intro j) <;> simp [u,toAlbert,δ,ev,scale,e,hn,apply_ite]
def qs (X Y : QA) : QA := ⟨X.a-Y.a,X.b-Y.b,X.c-Y.c,fun i => X.x i-Y.x i,fun i => X.y i-Y.y i,fun i => X.z i-Y.z i⟩
def qt (X : QA) : ℚ := X.a+X.b+X.c
theorem qs_spec {s X Y A B} (h : Rep s X A) (g : Rep s Y B) : Rep s (qs X Y) (Albert.sub A B) := by
  constructor <;> (try intro i) <;> simp only [qs,Albert.sub,Rat.cast_sub,h.a,h.b,h.c,h.x,h.y,h.z,g.a,g.b,g.c,g.x,g.y,g.z] <;> ring
theorem qt_spec {s X A} (h : Rep s X A) : (qt X : ℝ) = s * jtrace A := by simp [qt,jtrace,h.a,h.b,h.c,mul_add]
def deriv (X Y W : QA) := qs (qm X (qm Y W)) (qm Y (qm X W))
theorem deriv_spec {s t r X Y W A B Z} (h : Rep s X A) (g : Rep t Y B) (k : Rep r W Z) : Rep (s*(t*r)) (deriv X Y W) (jderiv A B Z) := by
  apply qs_spec (qm_spec h (qm_spec g k)); simpa only [mul_left_comm t s] using qm_spec g (qm_spec h k)
end FrameCert
noncomputable def pairScale (p : IncTuple 2) := scale (p.val 0) * scale (p.val 1)
def ratFrame (p q : IncTuple 2) : ℚ := -2 * qt (qm (deriv (u (q.val 0)) (u (q.val 1)) (u (p.val 0))) (u (p.val 1))) / (weight (q.val 0) * weight (q.val 1))
theorem frame2_rat_entry (p q : IncTuple 2) : pairScale p * (frame2 (formUnit q) p) = (ratFrame p q : ℝ) * pairScale q := by
  have h := qt_spec (qm_spec (deriv_spec (u_spec (q.val 0)) (u_spec (q.val 1)) (u_spec (p.val 0))) (u_spec (p.val 1)))
  rw [frame2_column]; simp only [PiLp.smul_apply,smul_eq_mul,ratFrame,Rat.cast_div,Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat,h,scale_sq,pairScale]
  change _ * (-4 * ((1/2:ℝ) * _)) = _
  field_simp [ne_of_gt (scale_pos _)]; ring
end F4InstantonComplex
