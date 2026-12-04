import Lemmas.AlbertOrbitCoordinates
import Lemmas.CompactConstrainedOrbit
namespace F4InstantonComplex
noncomputable section
abbrev OpV := V →L[ℝ] V
def liftOp (T : OpV) (p : AC) : AC := (p.1, T p.2)
def cMul (p q : AC) := EX (jmul (DX p) (DX q))
def cSub (p q : AC) := EX ((DX p).sub (DX q))
def cDet (p : AC) := jdet (DX p)
private lemma propEX {S : Type*} [TopologicalSpace S] (X : S → Albert)
    (ha : Continuous (fun t => (X t).a)) (hb : Continuous (fun t => (X t).b)) (hc : Continuous (fun t => (X t).c))
    (hx : ∀ i, Continuous (fun t => (X t).x i)) (hy : ∀ i, Continuous (fun t => (X t).y i)) (hz : ∀ i, Continuous (fun t => (X t).z i)) : Continuous (fun t => EX (X t)) := by
  apply Continuous.prodMk
  · dsimp [EX, jtrace]; fun_prop
  · apply (PiLp.continuous_toLp 2 _).comp; apply continuous_pi; intro i
    dsimp; split_ifs <;> fun_prop
private lemma omul_cont : Continuous (fun p : Octonion × Octonion => omul p.1 p.2) := by
  apply continuous_pi; intro k; unfold omul; apply continuous_finsetSum; intro i _; apply continuous_finsetSum; intro j _
  split_ifs <;> fun_prop
private lemma conj_cont : Continuous oconj := by
  apply continuous_pi; intro i; unfold oconj; split_ifs <;> fun_prop
private lemma ocoord {S : Type*} [TopologicalSpace S] {f g : S → Octonion} (hf : Continuous f) (hg : Continuous g) (k : Fin 8) : Continuous (fun t => omul (f t) (g t) k) := (continuous_apply k).comp (omul_cont.comp (hf.prodMk hg))
private lemma ocprod {S : Type*} [TopologicalSpace S] {f g : S → Octonion} (hf : Continuous f) (hg : Continuous g) (k : Fin 8) : Continuous (fun t => omul (oconj (f t)) (oconj (g t)) k) := ocoord (conj_cont.comp hf) (conj_cont.comp hg) k
private lemma cMul_cont : Continuous (fun u : AC × AC => cMul u.1 u.2) := by
  apply propEX
  all_goals dsimp only [DX, toAlbert, jmul, odot]
  all_goals first | (solve | fun_prop) | (intro k; apply Continuous.const_mul; apply Continuous.add; apply Continuous.add; apply Continuous.add; all_goals first | (apply ocprod <;> fun_prop) | fun_prop)
private lemma cSub_cont : Continuous (fun u : AC × AC => cSub u.1 u.2) := by
  apply propEX
  all_goals dsimp [DX, toAlbert, Albert.sub]; fun_prop
private lemma cDet_cont : Continuous cDet := by
  unfold cDet jdet; dsimp only [DX, toAlbert, odot]
  apply Continuous.sub; apply Continuous.sub; apply Continuous.sub; apply Continuous.add
  all_goals first | fun_prop | (apply Continuous.const_mul; apply ocoord; exact omul_cont.comp (Continuous.prodMk (by fun_prop) (by fun_prop)); fun_prop)
def orbitConstraints : Set OpV := {T | (∀ p q, liftOp T (cMul p q) = cMul (liftOp T p) (liftOp T q)) ∧ (∀ p q, liftOp T (cSub p q) = cSub (liftOp T p) (liftOp T q)) ∧ ∀ p, cDet (liftOp T p) = cDet p}
def orbitGroup : Set (V ≃ₗᵢ[ℝ] V) := {g | g.toLinearIsometry.toContinuousLinearMap ∈ orbitConstraints}
private lemma lift_cont (p : AC) : Continuous (fun T => liftOp T p) := continuous_const.prodMk (continuous_id.clm_apply continuous_const)
theorem orbitConstraints_closed : IsClosed orbitConstraints := by
  unfold orbitConstraints; rw [Set.ofPred_and, Set.ofPred_and]
  apply IsClosed.inter _ (IsClosed.inter _ _)
  · simp_rw [Set.ofPred_forall]; apply isClosed_iInter; intro p; apply isClosed_iInter; intro q
    exact isClosed_eq (lift_cont _) (cMul_cont.comp ((lift_cont p).prodMk (lift_cont q)))
  · simp_rw [Set.ofPred_forall]; apply isClosed_iInter; intro p; apply isClosed_iInter; intro q
    exact isClosed_eq (lift_cont _) (cSub_cont.comp ((lift_cont p).prodMk (lift_cont q)))
  · rw [Set.ofPred_forall]; apply isClosed_iInter; intro p
    exact isClosed_eq (cDet_cont.comp (lift_cont p)) continuous_const
theorem compact_albert_orbit (x : V) : IsCompact ((fun g : V ≃ₗᵢ[ℝ] V => g x) '' orbitGroup) := compact_constrained_orbit _ orbitConstraints_closed x
end
end F4InstantonComplex
