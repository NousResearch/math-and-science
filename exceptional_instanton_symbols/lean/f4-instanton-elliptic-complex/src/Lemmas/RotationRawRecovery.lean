import Lemmas.RotationSparseOps
import Lemmas.RotationRawProduct
namespace F4InstantonComplex.RotCert
open FrameCert
def okRow (r : Row) : Prop := ∀ p ∈ r, p.1 < 27
lemma ev_append (r t : Row) : ev (r++t) = ev r + ev t := by induction r with | nil => simp [ev] | cons p r ih => rcases p with ⟨n,k⟩; simp [ev,ih,add_assoc]
lemma ev_wt (r : Row) (k : ℤ) : ev (wt r k) = (k:ℝ) • ev r := by
  induction r with
  | nil => simp [wt,ev]
  | cons p r ih => rcases p with ⟨n,l⟩; change ((k*l:ℤ):ℝ) • _ + ev (wt r k) = _; simp [ev,ih,smul_add,smul_smul]
lemma ev_bind (L : AC →ₗ[ℝ] AC) (r : Row) (f : ℕ → Row) (hf : ∀ p ∈ r, ev (f p.1) = L (ac (raw p.1))) : ev (bindR r f) = L (ev r) := by
  induction r with
  | nil => simp [bindR,ev]
  | cons p r ih =>
    rcases p with ⟨n,k⟩; change ev (wt (f n) k ++ bindR r f) = L _
    rw [ev_append,ev_wt,hf _ List.mem_cons_self,ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))]; simp [ev]
lemma ev_bi (r t : Row) (hr : okRow r) (ht : okRow t) : ev (biR r t) = (2:ℝ) • coordJordan (ev r) (ev t) := by
  apply ev_bind ((2:ℝ) • coordJordan.flip (ev t)); intro p hp
  apply ev_bind ((2:ℝ) • coordJordan (ac (raw p.1))); intro q hq
  exact ev_prod ⟨p.1,hr p hp⟩ ⟨q.1,ht q hq⟩
lemma prod_ok : ∀ n m : Fin 27, (prod n m).all (fun p => decide (p.1<27)) = true := by decide +kernel
lemma ok_prod (n m : Fin 27) : okRow (prod n m) := by intro p h; exact of_decide_eq_true (List.all_eq_true.mp (prod_ok n m) p h)
lemma ok_rot (u n : Fin 27) (z : ℤ) : okRow (rot u z n) := by
  have cy (v : ℕ) : cyc v < 27 := by unfold cyc; omega
  have oc (j : ℕ) (k : ℤ) (t : Row) (hj : j<27) (ht : okRow t) : okRow ((j,k)::t) := by intro p hp; rcases List.mem_cons.mp hp with rfl|e; exact hj; exact ht _ e
  have oz : okRow [] := by intro p; simp
  have ow (r : Row) (l : ℤ) (h : okRow r) : okRow (wt r l) := by intro q hq; obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq; exact h p hp
  dsimp only [rot]; repeat' split
  all_goals repeat' first | apply oc | apply ow | exact oz | exact cy _ | exact u.isLt | exact n.isLt | exact ok_prod u n
noncomputable def Lft (F : OpV) : AC →ₗ[ℝ] AC := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap F.toLinearMap
lemma raw_preserve (u : Fin 27) (z : Fin 9) (F : OpV) (hr : ∀ n : Fin 27, ev (rot u z n) = ((1+(z.val:ℝ)*z.val)^2) • Lft F (ac (raw n))) (hc : ∀ n m : Fin 27, test u z n m = true) (n m : Fin 27) : liftOp F (cMul (ac (raw n)) (ac (raw m))) = cMul (liftOp F (ac (raw n))) (liftOp F (ac (raw m))) := by
  let D := (1+(z.val:ℝ)*z.val)^2
  let X := ac (raw n); let Y := ac (raw m); let T := Lft F
  have hh := fast_sound _ (hc n m)
  change ev (wt _ _ ++ wt _ _) = 0 at hh
  rw [ev_append,ev_wt,ev_wt,ev_bi _ _ (ok_rot u n z) (ok_rot u m z),hr n,hr m] at hh
  have et := ev_bind (D • T) (prod n m) (rot u z) (fun p hp => hr ⟨p.1,ok_prod n m p hp⟩)
  rw [et,ev_prod] at hh
  push_cast at hh
  have hd : (2:ℝ)*D*D ≠ 0 := by dsimp [D]; positivity
  change T (coordJordan X Y) = coordJordan (T X) (T Y)
  apply smul_right_injective AC hd
  change D • ((D • T) ((2:ℝ) • coordJordan X Y)) + (-1:ℝ) • ((2:ℝ) • coordJordan (D • T X) (D • T Y)) = 0 at hh
  simp only [LinearMap.smul_apply,map_smul,smul_smul] at hh
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg,neg_mul,mul_neg,one_mul,neg_smul,mul_assoc,mul_comm,mul_left_comm] using hh)
end F4InstantonComplex.RotCert
