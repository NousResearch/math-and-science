import Lemmas.FrameSparse
import Lemmas.FrameGram
namespace F4InstantonComplex.FrameCert
def component (h : ℕ) : Fin 8 := ⟨h%8,by omega⟩
private theorem qd_hom {b h x y} (hb : b%8=0) (f : OctH h b x) : qd x y = x (component h) * y (component h) := by
  unfold qd; rw [Finset.sum_eq_single (component h)]
  · intro j _ hj; have t := f j
    have ne : h ≠ b+j.val := by intro e; apply hj; apply Fin.ext; simp [component,e,Nat.add_mod,hb,Nat.mod_eq_of_lt j.isLt]
    rw [t.resolve_right ne,zero_mul]
  · simp
def gram (h : ℕ) (X Y : QA) : ℚ :=
  let k := component h
  if h=0 then X.a*Y.a+X.b*Y.b+X.c*Y.c
  else if h=8+k.val then 2*(X.x k*Y.x k)
  else if h=16+k.val then 2*(X.y k*Y.y k)
  else 2*(X.z k*Y.z k)
theorem gram_spec {h X} (f : Hom h X) (Y) : innerQ X Y = gram h X Y := by
  rw [innerQ,qd_hom (by decide : 8%8=0) f.x,qd_hom (by decide : 16%8=0) f.y,qd_hom (by decide : 24%8=0) f.z]; unfold gram; dsimp only
  generalize he : component h = k
  have t := k.isLt
  by_cases e : h=0
  · rw [if_pos e,(f.x k).resolve_right (by omega),(f.y k).resolve_right (by omega),(f.z k).resolve_right (by omega)]; ring
  rw [if_neg e,f.a.resolve_right e,f.b.resolve_right e,f.c.resolve_right e]; simp only [zero_mul,zero_add]
  by_cases x : h=8+k.val
  · rw [if_pos x,(f.y k).resolve_right (by omega),(f.z k).resolve_right (by omega)]; ring
  rw [if_neg x,(f.x k).resolve_right x]; by_cases y : h=16+k.val
  · rw [if_pos y,(f.z k).resolve_right (by omega)]; ring
  rw [if_neg y,(f.y k).resolve_right y]; ring
def fast (i j a b : Fin 26) : ℚ := -2 * (gram (deg b ^^^ deg i) (bp b i) (bp a j) - gram (deg a ^^^ deg i) (bp a i) (bp b j)) / (weight a*weight b)
theorem fast_spec (p q : IncTuple 2) : ratFrame p q = fast (p.val 0) (p.val 1) (q.val 0) (q.val 1) := by
  unfold ratFrame fast; rw [qtrace_deriv,gram_spec (hom_qm (hom_u (q.val 1)) (hom_u (p.val 0))),gram_spec (hom_qm (hom_u (q.val 0)) (hom_u (p.val 0)))]; simp only [bp_spec]
end F4InstantonComplex.FrameCert
