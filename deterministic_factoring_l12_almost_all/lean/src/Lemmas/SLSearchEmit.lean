import Lemmas.SLSearchFull
namespace V7.SL.Ctrl
/-- Constructor-level interface allows lowering into any shared register syntax with these six forms. -/
structure Target (S : Type) (k : ℕ) where
  skip : S
  lit : Fin k → ℕ → S
  set : Op → Fin k → Fin k → Fin k → S
  seq : S → S → S
  cond : Fin k → S → S → S
  rep : Fin k → S → S
def emit {S k} (T : Target S k) : Stmt k → S
  | .skip => T.skip | .lit d x => T.lit d x | .set o d x y => T.set o d x y
  | .seq p q => T.seq (emit T p) (emit T q) | .cond x p q => T.cond x (emit T p) (emit T q) | .rep x p => T.rep x (emit T p)
structure Target.Laws {S k} (T : Target S k) (ev : S → Vec k → Vec k) : Prop where
  skip : ∀ v, ev T.skip v = v
  lit : ∀ d x v, ev (T.lit d x) v = Function.update v d x
  set : ∀ o d x y v, ev (T.set o d x y) v = Function.update v d (o.val (v x) (v y))
  seq : ∀ p q v, ev (T.seq p q) v = ev q (ev p v)
  cond : ∀ x p q v, ev (T.cond x p q) v = if v x=0 then ev p v else ev q v
  rep : ∀ x p v, ev (T.rep x p) v = ((ev p)^[v x]) v
theorem emitCorrect {S k} (T : Target S k) (ev : S → Vec k → Vec k) (laws : T.Laws ev) (p : Stmt k) : ev (emit T p) = p.eval := by
  induction p with
  | skip => funext v;exact laws.skip v
  | lit d x => funext v;exact laws.lit d x v
  | set o d x y => funext v;exact laws.set o d x y v
  | seq p q a b => funext v;simp only [emit,laws.seq,a,b,Stmt.eval]
  | cond x p q a b => funext v;simp only [emit,laws.cond,a,b,Stmt.eval]
  | rep x p a => funext v;simp only [emit,laws.rep,a,Stmt.eval]
theorem emittedSearch {S} (T : Target S 96) (ev : S → Mem → Mem) (laws : T.Laws ev) (D : ℕ) (v : Mem) (trial : Stmt 64) (hN : 1 < v 0) (ok : ∀ t : Vec 64, t 0 = v 0 → trial.eval t 7 = GuardNat.run (v 0) (t 1) (t 2) (t 3) (t 4) (t 5) (t 6)) : ev (emit T (full D trial)) v 0 = V7.search D (v 0) := by rw [emitCorrect T ev laws];exact fullCorrect D v trial hN ok
end V7.SL.Ctrl
