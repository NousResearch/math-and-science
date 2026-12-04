import Lemmas.SLSearchCorrect
namespace V7.SL.Ctrl
/-- The low 64 registers are embedded without modifying their ABI numbers. -/
def low : Fin 64 ↪ Reg := ⟨fun i => ⟨i.val, by omega⟩,fun i j h => Fin.ext (congrArg (fun t : Reg => t.val) h)⟩
def liftTrial : Stmt 64 → Prog
  | .skip => .skip
  | .lit d x => .lit (low d) x
  | .set o d x y => .set o (low d) (low x) (low y)
  | .seq p q => .seq (liftTrial p) (liftTrial q)
  | .cond x p q => .cond (low x) (liftTrial p) (liftTrial q)
  | .rep x p => .rep (low x) (liftTrial p)
def restrict (v : Mem) : Vec 64 := fun i => v (low i)
theorem liftCorrect (p : Stmt 64) (v : Mem) : restrict ((liftTrial p).eval v) = p.eval (restrict v) ∧ ∀ i : Reg, 64 ≤ i.val → (liftTrial p).eval v i = v i := by
  induction p generalizing v with
  | skip => exact ⟨rfl,fun _ _ => rfl⟩
  | lit d x =>
    constructor
    · funext i;by_cases h : i=d <;> simp [liftTrial,Stmt.eval,restrict,h]
    · intro i hi;have h : i ≠ low d := by intro h;subst i;change 64 ≤ d.val at hi;omega
      simp [liftTrial,Stmt.eval,Function.update_of_ne h]
  | set o d x y =>
    constructor
    · funext i;by_cases h : i=d <;> simp [liftTrial,Stmt.eval,restrict,Function.update_apply,h]
    · intro i hi;have h : i ≠ low d := by intro h;subst i;change 64 ≤ d.val at hi;omega
      simp [liftTrial,Stmt.eval,Function.update_of_ne h]
  | seq p q hp hq =>
    obtain ⟨a,b⟩ := hp v
    obtain ⟨c,d⟩ := hq ((liftTrial p).eval v)
    exact ⟨c.trans (congrArg q.eval a),fun i hi => (d i hi).trans (b i hi)⟩
  | cond x p q hp hq =>
    by_cases h : v (low x)=0
    · simpa [liftTrial,Stmt.eval,restrict,h] using hp v
    · simpa [liftTrial,Stmt.eval,restrict,h] using hq v
  | rep x p hp =>
    change restrict (((liftTrial p).eval^[v (low x)]) v) = (p.eval^[v (low x)]) (restrict v) ∧ ∀ i : Reg, 64 ≤ i.val → ((liftTrial p).eval^[v (low x)]) v i = v i
    generalize v (low x) = m
    induction m generalizing v with
    | zero => exact ⟨rfl,fun _ _ => rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
      obtain ⟨a,b⟩ := hp v
      obtain ⟨c,d⟩ := ih ((liftTrial p).eval v)
      exact ⟨c.trans (congrArg (p.eval^[m]) a),fun i hi => (d i hi).trans (b i hi)⟩
theorem liftOK (N : ℕ) (p : Stmt 64) (f) (ok : ∀ v : Vec 64, v 0 = N → p.eval v 7 = f (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) : TrialOK N (liftTrial p) f := by
  intro v h
  obtain ⟨a,b⟩ := liftCorrect p v
  exact ⟨(congrFun a 7).trans (ok _ h),b⟩
end V7.SL.Ctrl
