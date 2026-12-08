import Lemmas.FrameSupport
import Lemmas.TraceAssociativity
namespace F4InstantonComplex.FrameCert
def innerQ (X Y : QA) := X.a*Y.a+X.b*Y.b+X.c*Y.c+2*(qd X.x Y.x+qd X.y Y.y+qd X.z Y.z)
theorem tqm (X Y) : qt (qm X Y) = innerQ X Y := by simp only [qt,qm,innerQ]; ring
private noncomputable def innerR (X Y : Albert) := jtrace (jmul X Y)
private theorem subtr (X Y Z : Albert) : innerR (Albert.sub X Y) Z = innerR X Z - innerR Y Z := by simp [innerR,jtrace,jmul,Albert.sub,odot,sub_mul,Finset.sum_sub_distrib]; ring
private def liftA (X : QA) : Albert := ⟨X.a,X.b,X.c,fun i => (X.x i : ℝ),fun i => (X.y i : ℝ),fun i => (X.z i : ℝ)⟩
private theorem lift_spec (X) : Rep 1 X (liftA X) := by constructor <;> (try intro i) <;> simp [liftA]
private theorem lqm (X Y) : Rep 1 (qm X Y) (jmul (liftA X) (liftA Y)) := by simpa using qm_spec (lift_spec X) (lift_spec Y)
theorem qtrace_deriv (A B X Y : QA) : qt (qm (deriv A B X) Y) = innerQ (qm B X) (qm A Y) - innerQ (qm A X) (qm B Y) := by
  have t := qt_spec (qm_spec (deriv_spec (lift_spec A) (lift_spec B) (lift_spec X)) (lift_spec Y))
  have t₁ := qt_spec (qm_spec (lqm B X) (lqm A Y)); have t₂ := qt_spec (qm_spec (lqm A X) (lqm B Y))
  simp only [one_mul,tqm] at t₁ t₂
  simp only [one_mul,jderiv] at t
  apply Rat.cast_injective (α := ℝ); rw [Rat.cast_sub,t,t₁,t₂, ← trace_assoc, ← trace_assoc]; exact subtr ..
end F4InstantonComplex.FrameCert
