import Lemmas.TracePackedReplay
import Lemmas.TraceFastPrim
namespace E6InstantonComplex.TraceGr
set_option maxRecDepth 8000
def sigDot (u v : Sig) := (u.zipWith (fun a b => a.1*b.2) v).sum
def xCross (p q : TFPos) := sigDot (lookup p.1 q.2) (lookup q.1 p.2)
private lemma sigDot_same {α} (l : List α) (f h : α → ℤ × ℤ) : sigDot (l.map f) (l.map h) = (l.map fun k => (f k).1*(h k).2).sum := by induction l with | nil => rfl | cons k l ih => simp only [sigDot,List.map_cons,List.zipWith_cons_cons,List.sum_cons] at ih ⊢; rw [ih]
private instance : Std.Associative (fun a b : G => a ^^^ b) := ⟨Fin.xor_assoc (show 64=2^6 by decide)⟩
private instance : Std.Commutative (fun a b : G => a ^^^ b) := ⟨Fin.xor_comm⟩
private lemma switch (a b c d : G) (h : a ^^^ b = c ^^^ d) : a ^^^ d = c ^^^ b := by
  have t (x y z : G) : (x ^^^ y) ^^^ (y ^^^ z) = x ^^^ z := by calc
    _ = (x ^^^ z) ^^^ (y ^^^ y) := by ac_rfl
    _ = _ := by rw [Fin.xor_self,Fin.xor_zero]
  calc
    _ = (a ^^^ b) ^^^ (b ^^^ d) := (t _ _ _).symm
    _ = (c ^^^ d) ^^^ (d ^^^ b) := by rw [h,Fin.xor_comm b d]
    _ = _ := t _ _ _
lemma xCross_eq (p q : TFPos) (h : grade p = grade q) : xCross p q = localCross p q := by
  have e := switch _ _ _ _ h
  simp only [xCross,lookup_eq,signature,←e,sigDot_same,few_eq,localCross]
def left (p : TFPos) : TFPos := (tfMate p.1,p.2)
private lemma leftG (p : TFPos) : grade (left p) = grade p ^^^ 32 := by
  change wgIndexGrade (tfMate p.1) ^^^ wgIndexGrade p.2 = _; rw [(by decide +kernel : ∀ i, wgIndexGrade (tfMate i) = wgIndexGrade i ^^^ 32)]; unfold grade; ac_rfl
def xCZ (p q : TFPos) := xCross p q + tfSign p.1 * tfSign q.1 * xCross (left p) (left q)
lemma xCZ_eq (p q : TFPos) (h : grade p = grade q) : xCZ p q = localCZ p q := by rw [xCZ,xCross_eq p q h,xCross_eq (left p) (left q) (by rw [leftG,leftG,h])]; rfl
def xZ (p q : TFPos) := 896*(tfBase p q+tfBase q p)-tfW q*(xCZ p q+xCZ q p)
lemma xZ_eq (p q : TFPos) (h : grade p = grade q) : xZ p q = localZ p q := by simp only [xZ,localZ,xCZ_eq p q h,xCZ_eq q p h.symm]
def xGrid (g : G) := let l := items g; l.map fun p => l.map (xZ p)
lemma xGrid_eq (g : G) : xGrid g = grid g := by
  apply List.map_congr_left; intro p hp; apply List.map_congr_left; intro q hq; apply xZ_eq; exact (of_decide_eq_true (List.mem_filter.mp hp).2).trans (of_decide_eq_true (List.mem_filter.mp hq).2).symm
theorem fast_sound (g : G) (h : packTest (xGrid g) = true) : poly (block g) = 0 := by apply replay_sound; simpa only [replay,xGrid_eq] using h
end E6InstantonComplex.TraceGr
