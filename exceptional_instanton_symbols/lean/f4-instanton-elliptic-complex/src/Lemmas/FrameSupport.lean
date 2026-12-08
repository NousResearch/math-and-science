import Lemmas.FrameHomogeneous
namespace F4InstantonComplex
open FrameCert
namespace FrameCert
def deg (i : Fin 26) : ℕ := if i.val < 2 then 0 else i.val+6
theorem hom_u (i) : Hom (deg i) (u i) := by
  constructor <;> (try intro j) <;> simp only [u,δ,deg,At] <;> split_ifs <;> solve | left; norm_num | right; omega
private theorem sub_at {h k x y} (f : At h k x) (g : At h k y) : At h k (x-y) := by rcases f with e|e <;> rcases g with d|d <;> simp_all [At]
theorem hom_qs {h X Y} (f : Hom h X) (g : Hom h Y) : Hom h (qs X Y) := ⟨sub_at f.a g.a,sub_at f.b g.b,sub_at f.c g.c,fun i => sub_at (f.x i) (g.x i),fun i => sub_at (f.y i) (g.y i),fun i => sub_at (f.z i) (g.z i)⟩
theorem hom_deriv {h l k X Y W} (f : Hom h X) (g : Hom l Y) (w : Hom k W) : Hom ((h^^^l)^^^k) (deriv X Y W) := by
  apply hom_qs
  · simpa only [Nat.xor_assoc] using hom_qm f (hom_qm g w)
  · rw [Nat.xor_comm h l, Nat.xor_assoc]; exact hom_qm g (hom_qm f w)
theorem grade_pair (p : IncTuple 2) : grade p = deg (p.val 0) ^^^ deg (p.val 1) := by simp [grade,deg,List.ofFn_succ]
theorem rat_cross (p q : IncTuple 2) (h : grade p ≠ grade q) : ratFrame p q = 0 := by
  have t := hom_qm (hom_deriv (hom_u (q.val 0)) (hom_u (q.val 1)) (hom_u (p.val 0))) (hom_u (p.val 1))
  have ne : ((deg (q.val 0) ^^^ deg (q.val 1)) ^^^ deg (p.val 0)) ^^^ deg (p.val 1) ≠ 0 := by
    rw [Nat.xor_assoc (deg (q.val 0) ^^^ _),← grade_pair,← grade_pair]; exact fun e => h (Nat.xor_eq_zero_iff.mp e).symm
  simp [ratFrame,qt,t.a.resolve_right ne,t.b.resolve_right ne,t.c.resolve_right ne]
end FrameCert
theorem frame2_cross_grade (p q : IncTuple 2) (h : grade p ≠ grade q) : frame2 (formUnit q) p = 0 := by
  have e := frame2_rat_entry p q
  rw [rat_cross p q h] at e
  have hp : pairScale p ≠ 0 := ne_of_gt (mul_pos (scale_pos _) (scale_pos _))
  exact (mul_eq_zero.mp (by simpa using e)).resolve_left hp
end F4InstantonComplex
