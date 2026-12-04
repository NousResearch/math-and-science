import Lemmas.SLSearchShared
import Lemmas.SLCost
import Lemmas.SLInitWidth
namespace V7.SL.Ctrl.Price
abbrev cost {k} (p : Ctrl.Stmt k) (v : Ctrl.Vec k) := V7.SL.price (emit (Shared.target k) p) v
def Fit {k} (W : ℕ) (v : Ctrl.Vec k) := ∀ i, (v i).size ≤ W
def C (W : ℕ) := 200*(4*W+2)^2
lemma overhead (W : ℕ) : 14*W+20 ≤ C W := by unfold C; nlinarith [Nat.zero_le (W^2)]
lemma update {k W} {v : Ctrl.Vec k} (h : Fit W v) (d : Fin k) {x : ℕ} (hx : x.size ≤ W) : Fit W (Function.update v d x) := by intro i; by_cases e : i=d <;> simp [e,Function.update_of_ne,hx,h i]
lemma eop (o : Ctrl.Op) (x y : ℕ) : (Shared.op o).val x y = o.val x y := by cases o <;> rfl
lemma cj {k} (p q : Ctrl.Stmt k) (v : Ctrl.Vec k) : cost (.seq p q) v = cost p v + cost q (p.eval v) := by change _ + V7.SL.price _ ((emit (Shared.target k) p).eval v) = _; rw [emitCorrect _ _ (Shared.laws k)]
lemma cc {k} (d : Fin k) (p q : Ctrl.Stmt k) (v : Ctrl.Vec k) : cost (.cond d p q) v = (if v d=0 then cost p v else cost q v)+1 := rfl
lemma cr {k} (d : Fin k) (p : Ctrl.Stmt k) (v : Ctrl.Vec k) : cost (.rep d p) v = Block.Count.repeatBound (v d) (fun j => cost p ((p.eval^[j]) v)) := by change Block.Count.repeatBound _ (fun j => V7.SL.price _ (((emit (Shared.target k) p).eval^[j]) v)) = _; rw [emitCorrect _ _ (Shared.laws k)]
lemma litBound {k W} {v : Ctrl.Vec k} (hv : Fit W v) (d : Fin k) (z : ℕ) (hz : z.size ≤ W) : Fit W ((Ctrl.Stmt.lit d z).eval v) ∧ cost (.lit d z) v ≤ C W := by refine ⟨update hv _ hz,?_⟩;change 2*(v d).size+z.size+2 ≤ _; have := overhead W; have := hv d; omega
lemma setBound {k W} {v : Ctrl.Vec k} (hv : Fit W v) (o : Ctrl.Op) (d x y : Fin k) (hz : (o.val (v x) (v y)).size ≤ W) : Fit W ((Ctrl.Stmt.set o d x y).eval v) ∧ cost (.set o d x y) v ≤ C W := by
  refine ⟨update hv _ hz,?_⟩; change V7.SL.fee (Shared.op o) _ _ _ ≤ _; unfold V7.SL.fee C;rw [eop];gcongr; have := hv d;have := hv x;have := hv y;omega
def nodes {k} : Ctrl.Stmt k → ℕ | .seq p q => nodes p+nodes q | .cond _ p q => nodes p+nodes q+1 | _ => 1
def Small {k} (W : ℕ) : Ctrl.Stmt k → Prop | .skip => True | .lit _ z => z.size ≤ W | .set o _ _ _ => o = .copy ∨ o = .mod ∨ o = .sub ∨ o = .div | .seq p q | .cond _ p q => Small W p ∧ Small W q | .rep .. => False
theorem safeSmall {k W} (p : Ctrl.Stmt k) (hs : Small W p) (v : Ctrl.Vec k) (hv : Fit W v) : Fit W (p.eval v) ∧ cost p v ≤ nodes p*C W := by
  induction p generalizing v with
  | skip => exact ⟨hv,by change 1 ≤ 1*C W; have := overhead W;omega⟩
  | lit d z => simpa [nodes] using litBound hv d z hs
  | set o d x y =>
    apply And.imp_right (by simp [nodes]) (setBound hv o d x y ?_)
    rcases hs with h|h|h|h <;> subst o
    · exact hv x
    · exact (Nat.size_le_size (Nat.mod_le ..)).trans (hv x)
    · exact (Nat.size_le_size (Nat.sub_le ..)).trans (hv x)
    · exact (Nat.size_le_size (Nat.div_le_self ..)).trans (hv x)
  | seq p q hp hq => obtain ⟨a,b⟩ := hp hs.1 v hv;obtain ⟨c,d⟩ := hq hs.2 _ a;exact ⟨c,by rw [cj,nodes,Nat.add_mul];omega⟩
  | cond r p q hp hq =>
    obtain ⟨a,b⟩ := hp hs.1 v hv;obtain ⟨c,d⟩ := hq hs.2 v hv
    have := overhead W
    by_cases h : v r=0 <;> simp only [Ctrl.Stmt.eval,cc,h,ite_true,ite_false,nodes,Nat.add_mul,one_mul] <;> exact ⟨by assumption,by omega⟩
  | rep r p ih => exact hs.elim
end V7.SL.Ctrl.Price
