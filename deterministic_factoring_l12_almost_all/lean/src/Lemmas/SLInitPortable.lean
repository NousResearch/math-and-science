import Lemmas.SLInitWidth
namespace V7.SL.InitPortable
abbrev R := Fin 96 → ℕ
/-- The initializer only needs these seven arithmetic opcodes. -/
inductive IOp | copy | add | div | mul | sub | len | pow2 deriving DecidableEq
def IOp.val (o : IOp) (x y:ℕ) : ℕ := match o with | .copy => x | .add => x+y | .div => x/y | .mul => x*y | .sub => x-y | .len => x.size | .pow2 => 2^x
/-- An explicitly finite-register source term. No host functions, sqrt or cutoff instructions. -/
inductive Code | lit (d : Fin 96) (n : ℕ) | set (o : IOp) (d x y : Fin 96) | seq (p q : Code) | cond (x : Fin 96) (p q : Code) | rep (x : Fin 96) (p : Code)
def Code.eval : Code → R → R
  | .lit d n, v => Function.update v d n
  | .set o d x y, v => Function.update v d (o.val (v x) (v y))
  | .seq a b, v => b.eval (a.eval v)
  | .cond i a b, v => if v i=0 then a.eval v else b.eval v
  | .rep i a, v => a.eval^[v i] v
/-- Generic fold into any statement language implementing precisely these constructors. -/
structure Target (S:Type) where
  lit : Fin 96 → ℕ → S
  set : IOp → Fin 96 → Fin 96 → Fin 96 → S
  seq : S → S → S
  cond : Fin 96 → S → S → S
  rep : Fin 96 → S → S
def Code.compile {S:Type} (t:Target S) : Code → S
  | .lit d n => t.lit d n
  | .set o d x y => t.set o d x y
  | .seq p q => t.seq (p.compile t) (q.compile t)
  | .cond x p q => t.cond x (p.compile t) (q.compile t)
  | .rep x p => t.rep x (p.compile t)
structure Target.Laws {S:Type} (t:Target S) (ev:S→R→R) : Prop where
  lit : ∀ i c v, ev (t.lit i c) v = Function.update v i c
  set : ∀ o d x y v, ev (t.set o d x y) v = Function.update v d (o.val (v x) (v y))
  seq : ∀ p q v, ev (t.seq p q) v = ev q (ev p v)
  cond : ∀ i p q v, ev (t.cond i p q) v = if v i=0 then ev p v else ev q v
  rep : ∀ i p v, ev (t.rep i p) v = (ev p)^[v i] v
theorem compiledEval {S:Type} (t:Target S) (ev:S→R→R) (laws:t.Laws ev) (p:Code) : ev (p.compile t) = p.eval := by
  induction p with
  | lit d n => funext v;exact laws.lit d n v
  | set o d x y => funext v;exact laws.set o d x y v
  | seq p q hp hq => funext v;simp only [Code.compile,laws.seq,hp,hq,Code.eval]
  | cond i p q hp hq => funext v;simp only [Code.compile,laws.cond,hp,hq,Code.eval]
  | rep i p hp => funext v;simp only [Code.compile,laws.rep,hp,Code.eval]
end V7.SL.InitPortable
