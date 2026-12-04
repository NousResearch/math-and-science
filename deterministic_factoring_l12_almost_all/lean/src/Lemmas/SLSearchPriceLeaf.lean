import Lemmas.SLSearchPriceLift
namespace V7.SL.Ctrl.Price
def Fr (t : ℕ) : Prog → Prop | .skip => True | .lit d _ | .set _ d _ _ => d.val<64 ∨ t≤d.val | .seq p q | .cond _ p q => Fr t p ∧ Fr t q | .rep _ p => Fr t p
lemma frEval {t} (p : Prog) (h : Fr t p) (v : Mem) : Agree t (p.eval v) v := by
  intro i lo hi
  induction p generalizing v with
  | skip => rfl
  | lit d z =>
    have ne : i≠d := by intro e;subst i;change d.val<64 ∨ t≤d.val at h;omega
    exact Function.update_of_ne ne ..
  | set o d x y =>
    have ne : i≠d := by intro e;subst i;change d.val<64 ∨ t≤d.val at h;omega
    exact Function.update_of_ne ne ..
  | seq p q a b => exact (b h.2 _).trans (a h.1 _)
  | cond r p q a b => by_cases hr : v r=0 <;> simp [Stmt.eval,hr,a h.1 v,b h.2 v]
  | rep r p a => change (p.eval^[v r] v) i=v i;generalize v r=m;induction m generalizing v with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply,ih,a h]
lemma frLift (t) (p : Ctrl.Stmt 64) : Fr t (liftTrial p) := by induction p <;> simp_all [liftTrial,Fr] <;> exact Or.inl (Fin.isLt _ : (↑(_ : Fin 64) : ℕ)<64)
theorem leafBound {N U n W T} (p : V7.SL.Stmt 64) (hN : 0<N) (w1 : n+3 ≤ W) (w2 : U.size+N.size ≤ W) (tr : Contract N U n W T p) : Budget (policy N U n) W 78 (leaf (liftTrial (Shared.read p))) (T+40*C W) := by
  intro v lv fv
  let trial := liftTrial (Shared.read p)
  have frame := frEval (leaf trial) (t:=78) (by simp +decide [leaf,Fr,feed,cp,checkFactor,trial,frLift]) v
  have r66 : v 66=N := lv 66 (by decide) (by decide)
  have r67 : v 67=U := lv 67 (by decide) (by decide)
  have r68 : v 68=n := lv 68 (by decide) (by decide)
  have r73 : 1≤v 73 ∧ v 73≤n := lv 73 (by decide) (by decide)
  have r74 : 2≤v 74 ∧ v 74≤n^6 := lv 74 (by decide) (by decide)
  have r75 : 1≤v 75 ∧ v 75≤n^6 := lv 75 (by decide) (by decide)
  have r76 : 1≤v 76 ∧ v 76≤U := lv 76 (by decide) (by decide)
  have r77 : 1≤v 77 ∧ v 77≤U := lv 77 (by decide) (by decide)
  have wc := overhead W
  let q : Prog := .lit 80 2
  let m : Prog := .set .mod 80 77 80
  let z := m.eval (q.eval v)
  have f1 := litBound fv (80:Reg) 2 (by change 2 ≤ W;omega)
  have f2 := setBound f1.1 .mod 80 77 80 ((Nat.size_le_size (Nat.mod_le ..)).trans (f1.1 77))
  change Fit W z ∧ cost m (q.eval v) ≤ C W at f2
  have f1p : cost q v ≤ C W := f1.2
  have hp := feedFit z f2.1 (by omega) (by change v 73+3 ≤ W;omega) (by change (v 77).size+(v 66).size≤W;rw [r66];exact (Nat.add_le_add_right (Nat.size_le_size r77.2) _).trans w2)
  let t := feed.eval z
  have hdata : restrict t 0=v 66 ∧ restrict t 1=v 67 ∧ restrict t 2=v 68 ∧ restrict t 3=v 74 ∧ restrict t 4=v 75 ∧ restrict t 5=v 76 ∧ restrict t 6<N := by
    simp +decide only [restrict,low,t,feed,cp,seqAt,setAt,litAt,Op.val,z,m,q,ite_true,ite_false,true_and,r66];exact Nat.mod_lt _ hN
  obtain ⟨a,b,c,d,e,f,g⟩ := hdata
  have ht := tr (restrict t) (fun i => hp.1 (low i)) (a.trans r66) (b.trans r67) (c.trans r68) (d ▸ r74.1) (d ▸ r74.2) (e ▸ r75.1) (e ▸ r75.2) (f ▸ r76.1) (f ▸ r76.2) g
  have fc := liftNative p t ht hp.1
  have chk := safeSmall checkFactor (W:=W) (by simp +decide [checkFactor,Small,cp];omega) (trial.eval t) fc.1
  have chkP : cost checkFactor (trial.eval t) ≤ 20*C W := chk.2.trans (Nat.mul_le_mul_right _ (by decide))
  have mainP : cost (.seq feed (.seq trial checkFactor)) z ≤ T+32*C W := by rw [cj,cj];have := hp.2;have : cost trial t ≤ T := fc.2;change cost feed z + (cost trial t + cost checkFactor (trial.eval t)) ≤ _;omega
  change Fit W ((leaf trial).eval v) ∧ Agree 78 ((leaf trial).eval v) v ∧ cost (leaf trial) v ≤ _
  have ev : (leaf trial).eval v = (if v 78=0 then (if z 80=0 then z else checkFactor.eval (trial.eval t)) else v) := by by_cases h : v 78=0 <;> by_cases j : z 80=0 <;> simp only [leaf,Stmt.eval,h,ite_false,ite_true] <;> rfl
  rw [ev] at frame ⊢
  by_cases h : v 78=0
  · by_cases j : z 80=0
    · refine ⟨by simpa [h,j] using f2.1,frame,?_⟩
      change cost (.cond 78 (.seq q (.seq m (.cond 80 .skip _))) .skip) v ≤ _;rw [cc,if_pos h,cj,cj,cc,if_pos j];change _+(_+((1:ℕ)+1))+1 ≤ _;omega
    · refine ⟨by simpa [h,j] using chk.1,frame,?_⟩
      change cost (.cond 78 (.seq q (.seq m (.cond 80 .skip _))) .skip) v ≤ _;rw [cc,if_pos h,cj,cj,cc,if_neg j];change cost q v+(cost m (q.eval v)+(cost (.seq feed (.seq trial checkFactor)) z+1))+1 ≤ _;omega
  · refine ⟨by simpa [h] using fv,frame,?_⟩;rw [leaf,cc,if_neg h];change 1+1 ≤ _;omega
end V7.SL.Ctrl.Price
