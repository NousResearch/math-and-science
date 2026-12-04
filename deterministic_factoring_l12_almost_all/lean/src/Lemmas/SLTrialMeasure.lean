import Lemmas.SLTrial
import Lemmas.SLCost
namespace V7.SL.Trial
set_option maxRecDepth 8000
/-- Bound every executed write, including intermediate scratch values. -/
def writes (W:ℕ) : Cmd → Mem → Prop
  | .skip,_ => True | .lit _ x,_ => x.size≤W | .set o _ x y,v => (o.val (v x) (v y)).size≤W
  | .seq p q,v => writes W p v ∧ writes W q (p.eval v)
  | .cond x p q,v => if v x=0 then writes W p v else writes W q v
  | .rep x p,v => ∀ j<v x,writes W p (p.eval^[j] v)
def fits (W:ℕ) (v:Mem) := ∀ i,(v i).size≤W
/-- Unit work counts stack-loop overhead on entry and every iteration. -/
def work : Cmd → Mem → ℕ
  | .skip,_ | .lit ..,_ | .set ..,_ => 1
  | .seq p q,v => work p v+work q (p.eval v)
  | .cond x p q,v => (if v x=0 then work p v else work q v)+1
  | .rep x p,v => 1+v x+∑ j ∈ Finset.range (v x),work p (p.eval^[j] v)
def feeCap (W:ℕ) := 200*(4*W+2)^2
lemma overheadCap (W:ℕ) : 14*W+20≤feeCap W := by unfold feeCap;nlinarith [Nat.zero_le (W^2)]
lemma updateFit {W} {v:Mem} (h:fits W v) (d:R) {x:ℕ} (hx:x.size≤W) : fits W (Function.update v d x) := by intro i;by_cases e:i=d <;> simp [e,Function.update_of_ne,hx,h i]
theorem measurePrice (p:Cmd) (v:Mem) (W:ℕ) (hv:fits W v) (h:writes W p v) : fits W (p.eval v) ∧ price p v ≤ feeCap W * work p v := by
  have ho := overheadCap W
  induction p generalizing v with
  | skip => exact ⟨hv,by change 1≤feeCap W*1;omega⟩
  | lit d z => refine ⟨updateFit hv _ h,?_⟩;change 2*(v d).size+z.size+2≤feeCap W*1;change z.size≤W at h;have := hv d;omega
  | set o d x y =>
    refine ⟨updateFit hv _ h,?_⟩;change fee o (v d) (v x) (v y)≤feeCap W*1
    rw [Nat.mul_one];unfold fee feeCap;gcongr;change (o.val (v x) (v y)).size≤W at h;have := hv d;have := hv x;have := hv y;omega
  | seq p q a b =>
    obtain ⟨f,g⟩ := a v hv h.1;obtain ⟨j,l⟩ := b _ f h.2
    exact ⟨j,by simp only [price,work,Nat.mul_add];omega⟩
  | cond r p q a b =>
    by_cases hz:v r=0
    · simp only [writes,ite_eq_left hz] at h;obtain ⟨f,g⟩ := a v hv h;exact ⟨by simpa only [Stmt.eval,ite_eq_left hz] using f,by simp only [price,work,ite_eq_left hz,Nat.mul_add,Nat.mul_one];omega⟩
    · simp only [writes,ite_eq_right hz] at h;obtain ⟨f,g⟩ := b v hv h;exact ⟨by simpa only [Stmt.eval,ite_eq_right hz] using f,by simp only [price,work,ite_eq_right hz,Nat.mul_add,Nat.mul_one];omega⟩
  | rep r p a =>
    let t j := (p.eval^[j]) v
    have inv (j) (hj:j≤v r) : fits W (t j) := by
      induction j with
      | zero => exact hv
      | succ j ih => change fits W ((p.eval^[j+1]) v);rw [Function.iterate_succ_apply'];exact (a (t j) (ih (by omega)) (h j (by omega))).1
    refine ⟨inv _ le_rfl,?_⟩
    have sm : (∑ j ∈ Finset.range (v r),price p (t j)) ≤ feeCap W*(∑ j ∈ Finset.range (v r),work p (t j)) := by rw [Finset.mul_sum];exact Finset.sum_le_sum fun i hi => (a (t i) (inv i (Finset.mem_range.mp hi).le) (h i (Finset.mem_range.mp hi))).2
    have fr := hv r
    have mul := Nat.mul_le_mul_left (v r) (show 8*(v r).size+13≤feeCap W by omega)
    change 5*(v r).size+2+((∑ j ∈ Finset.range (v r),price p (t j))+v r*(8*(v r).size+13)+1)≤feeCap W*(1+v r+∑ j ∈ Finset.range (v r),work p (t j))
    rw [Nat.mul_add (feeCap W),Nat.mul_add (feeCap W),Nat.mul_one,Nat.mul_comm (feeCap W) (v r)];omega
end V7.SL.Trial
